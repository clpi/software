import Composition.Rules
import Composition.Learned

namespace Composition.Certificates

open SoftwareIsComposable SharedStatePrograms OperationalSimulation Composition.Rules Composition.Learned

set_option maxRecDepth 100000

def new_pr9 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.constant true) 2 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.constant false) 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_pr9 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 0)) 1 0)
  | ⟨1, _⟩ => (.write 0 (.constant true) 2)
  | ⟨2, _⟩ => (.write 0 (.constant false) 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_pr9 : LocalSimulation new_pr9 old_pr9 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_pr9 old_pr9 ⟨0, by decide⟩ from pc_fuse _ _ _ 1 _ _ _ _ _ rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_pr9 old_pr9 ⟨1, by decide⟩ from pc_halt _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_pr9 old_pr9 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_pr9 {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_pr9, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_pr9, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_pr9, right, roots, el, er⟩ ⟨old_pr9, right, roots, el, er⟩ sim_pr9
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_pr9rev : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 0)) 1 0)
  | ⟨1, _⟩ => (.write 0 (.constant true) 2)
  | ⟨2, _⟩ => (.write 0 (.constant false) 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_pr9rev : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.constant true) 2 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.constant false) 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def part_pr9rev : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.constant true) 2 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.constant false) 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def netN_pr9rev : Network 1 3 3 := ⟨new_pr9rev, part_pr9rev, [⟨0, 0, 0⟩], true, true⟩
def netO_pr9rev : Network 1 3 3 := ⟨old_pr9rev, part_pr9rev, [⟨0, 0, 0⟩], true, true⟩
def reachO_pr9rev : List (Config 1 3 3) := [⟨0, 0, 0⟩, ⟨0, 2, 1⟩, ⟨2, 0, 1⟩]

/-- With this partner the new network makes an observation the old one
    never makes, under the same observer. -/
theorem refuted_pr9rev :
    OperationalBridge.Emits netN_pr9rev OperationalExamples.observe .collision ∧
      ¬ OperationalBridge.Emits netO_pr9rev OperationalExamples.observe .collision :=
  ⟨emits_of_trace _ _ _ [⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 2, 1⟩, ⟨2, 2, 1⟩] (by decide),
   not_emits_of_check _ _ _ reachO_pr9rev (by decide)⟩

def new_pr9learned : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.constant true) 2 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.constant false) 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_pr9learned : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 0)) 1 0)
  | ⟨1, _⟩ => (.write 0 (.constant true) 2)
  | ⟨2, _⟩ => (.write 0 (.constant false) 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_pr9learned : LocalSimulation new_pr9learned old_pr9learned :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_pr9learned old_pr9learned ⟨0, by decide⟩ from learned_3_general _ _ 0 (.neg (.read 0)) 0 (.constant true) 2 0 1 rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_pr9learned old_pr9learned ⟨1, by decide⟩ from learned_4_general _ _ 1 rfl)
    | ⟨2, _⟩ => (show PcSim new_pr9learned old_pr9learned ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.constant false) 0 rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_pr9learned {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_pr9learned, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_pr9learned, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_pr9learned, right, roots, el, er⟩ ⟨old_pr9learned, right, roots, el, er⟩ sim_pr9learned
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w3 : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 5 2)
  | ⟨1, _⟩ => (.branch (.neg (.neg (.constant true))) 5 4)
  | ⟨2, _⟩ => (.write 1 (.conj (.neg (.read 0)) (.read 1)) 5)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨4, _⟩ => (.write 1 (.conj (.read 0) (.disj (.read 1) (.constant false))) 2)
  | ⟨5, _⟩ => (.jump 0)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w3 : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 5 2)
  | ⟨1, _⟩ => (.branch (.neg (.neg (.constant true))) 5 4)
  | ⟨2, _⟩ => (.write 1 (.conj (.neg (.read 0)) (.read 1)) 5)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨4, _⟩ => (.write 1 (.conj (.read 0) (.disj (.read 1) (.constant false))) 2)
  | ⟨5, _⟩ => (.jump 0)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w3 : LocalSimulation new_w3 old_w3 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w3 old_w3 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w3 old_w3 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w3 old_w3 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w3 old_w3 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w3 old_w3 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w3 old_w3 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w3 {r : Nat} (right : Program 2 r) (roots : List (Config 2 6 r)) (el er : Bool)
    {s : Config 2 6 r} (h : Reach (⟨new_w3, right, roots, el, er⟩ : Network 2 6 r) s) :
    Reach (⟨old_w3, right, roots, el, er⟩ : Network 2 6 r) s :=
  reach_refinement ⟨new_w3, right, roots, el, er⟩ ⟨old_w3, right, roots, el, er⟩ sim_w3
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w3l : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 5 2)
  | ⟨1, _⟩ => (.branch (.neg (.neg (.constant true))) 5 4)
  | ⟨2, _⟩ => (.write 1 (.conj (.neg (.read 0)) (.read 1)) 5)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨4, _⟩ => (.write 1 (.conj (.read 0) (.disj (.read 1) (.constant false))) 2)
  | ⟨5, _⟩ => (.jump 0)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w3l : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 5 2)
  | ⟨1, _⟩ => (.branch (.neg (.neg (.constant true))) 5 4)
  | ⟨2, _⟩ => (.write 1 (.conj (.neg (.read 0)) (.read 1)) 5)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨4, _⟩ => (.write 1 (.conj (.read 0) (.disj (.read 1) (.constant false))) 2)
  | ⟨5, _⟩ => (.jump 0)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w3l : LocalSimulation new_w3l old_w3l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w3l old_w3l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.read 1) 5 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w3l old_w3l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.neg (.neg (.constant true))) 5 4 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w3l old_w3l ⟨2, by decide⟩ from learned_0_general _ _ 2 1 (.conj (.neg (.read 0)) (.read 1)) 5 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w3l old_w3l ⟨3, by decide⟩ from learned_2_general _ _ 3 1 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w3l old_w3l ⟨4, by decide⟩ from learned_0_general _ _ 4 1 (.conj (.read 0) (.disj (.read 1) (.constant false))) 2 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w3l old_w3l ⟨5, by decide⟩ from learned_2_general _ _ 5 0 rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w3l {r : Nat} (right : Program 2 r) (roots : List (Config 2 6 r)) (el er : Bool)
    {s : Config 2 6 r} (h : Reach (⟨new_w3l, right, roots, el, er⟩ : Network 2 6 r) s) :
    Reach (⟨old_w3l, right, roots, el, er⟩ : Network 2 6 r) s :=
  reach_refinement ⟨new_w3l, right, roots, el, er⟩ ⟨old_w3l, right, roots, el, er⟩ sim_w3l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w4 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.conj (.conj (.read 0) (.read 1)) (.conj (.read 0) (.read 1))) 0 (.read 0) 4 0)
  | ⟨1, _⟩ => (.write 0 (.read 1) 1)
  | ⟨2, _⟩ => (.write 1 (.read 0) 2)
  | ⟨3, _⟩ => (.jump 2)
  | ⟨4, _⟩ => .halt
  | ⟨5, _⟩ => (.branch (.read 1) 5 2)
  | ⟨6, _⟩ => (.branch (.read 0) 2 6)
  | ⟨7, _⟩ => (.write 0 (.read 0) 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w4 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.conj (.read 0) (.read 1)) (.conj (.read 0) (.read 1))) 7 0)
  | ⟨1, _⟩ => (.write 0 (.read 1) 1)
  | ⟨2, _⟩ => (.write 1 (.read 0) 2)
  | ⟨3, _⟩ => (.jump 2)
  | ⟨4, _⟩ => .halt
  | ⟨5, _⟩ => (.branch (.read 1) 5 2)
  | ⟨6, _⟩ => (.branch (.read 0) 2 6)
  | ⟨7, _⟩ => (.write 0 (.read 0) 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w4 : LocalSimulation new_w4 old_w4 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w4 old_w4 ⟨0, by decide⟩ from pc_fuse _ _ _ 7 _ _ _ _ _ rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w4 old_w4 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w4 old_w4 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w4 old_w4 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w4 old_w4 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w4 old_w4 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w4 old_w4 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w4 old_w4 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w4 {r : Nat} (right : Program 2 r) (roots : List (Config 2 8 r)) (el er : Bool)
    {s : Config 2 8 r} (h : Reach (⟨new_w4, right, roots, el, er⟩ : Network 2 8 r) s) :
    Reach (⟨old_w4, right, roots, el, er⟩ : Network 2 8 r) s :=
  reach_refinement ⟨new_w4, right, roots, el, er⟩ ⟨old_w4, right, roots, el, er⟩ sim_w4
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w4l : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.conj (.conj (.read 0) (.read 1)) (.conj (.read 0) (.read 1))) 0 (.read 0) 4 0)
  | ⟨1, _⟩ => (.write 0 (.read 1) 1)
  | ⟨2, _⟩ => (.write 1 (.read 0) 2)
  | ⟨3, _⟩ => (.jump 2)
  | ⟨4, _⟩ => .halt
  | ⟨5, _⟩ => (.branch (.read 1) 5 2)
  | ⟨6, _⟩ => (.branch (.read 0) 2 6)
  | ⟨7, _⟩ => (.write 0 (.read 0) 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w4l : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.conj (.read 0) (.read 1)) (.conj (.read 0) (.read 1))) 7 0)
  | ⟨1, _⟩ => (.write 0 (.read 1) 1)
  | ⟨2, _⟩ => (.write 1 (.read 0) 2)
  | ⟨3, _⟩ => (.jump 2)
  | ⟨4, _⟩ => .halt
  | ⟨5, _⟩ => (.branch (.read 1) 5 2)
  | ⟨6, _⟩ => (.branch (.read 0) 2 6)
  | ⟨7, _⟩ => (.write 0 (.read 0) 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w4l : LocalSimulation new_w4l old_w4l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w4l old_w4l ⟨0, by decide⟩ from learned_3_general _ _ 0 (.conj (.conj (.read 0) (.read 1)) (.conj (.read 0) (.read 1))) 0 (.read 0) 4 0 7 rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w4l old_w4l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.read 1) 1 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w4l old_w4l ⟨2, by decide⟩ from learned_0_general _ _ 2 1 (.read 0) 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w4l old_w4l ⟨3, by decide⟩ from learned_2_general _ _ 3 2 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w4l old_w4l ⟨4, by decide⟩ from learned_4_general _ _ 4 rfl)
    | ⟨5, _⟩ => (show PcSim new_w4l old_w4l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.read 1) 5 2 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w4l old_w4l ⟨6, by decide⟩ from learned_1_general _ _ 6 (.read 0) 2 6 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w4l old_w4l ⟨7, by decide⟩ from learned_0_general _ _ 7 0 (.read 0) 4 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w4l {r : Nat} (right : Program 2 r) (roots : List (Config 2 8 r)) (el er : Bool)
    {s : Config 2 8 r} (h : Reach (⟨new_w4l, right, roots, el, er⟩ : Network 2 8 r) s) :
    Reach (⟨old_w4l, right, roots, el, er⟩ : Network 2 8 r) s :=
  reach_refinement ⟨new_w4l, right, roots, el, er⟩ ⟨old_w4l, right, roots, el, er⟩ sim_w4l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w6 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.neg (.neg (.read 1))) 3)
  | ⟨1, _⟩ => (.atomicTestWrite (.constant true) 1 (.neg (.disj (.constant true) (.read 0))) 3 3)
  | ⟨2, _⟩ => (.write 0 (.constant true) 0)
  | ⟨3, _⟩ => (.write 0 (.read 0) 2)
  | ⟨4, _⟩ => (.write 1 (.neg (.disj (.constant true) (.read 0))) 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w6 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.neg (.neg (.read 1))) 3)
  | ⟨1, _⟩ => (.branch (.constant true) 4 3)
  | ⟨2, _⟩ => (.branch (.conj (.read 1) (.read 1)) 0 4)
  | ⟨3, _⟩ => (.write 0 (.read 0) 2)
  | ⟨4, _⟩ => (.write 1 (.neg (.disj (.constant true) (.read 0))) 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def part_w6 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.neg (.neg (.read 1))) 3)
  | ⟨1, _⟩ => (.branch (.constant true) 4 3)
  | ⟨2, _⟩ => (.branch (.conj (.read 1) (.read 1)) 0 4)
  | ⟨3, _⟩ => (.write 0 (.read 0) 2)
  | ⟨4, _⟩ => (.write 1 (.neg (.disj (.constant true) (.read 0))) 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def netN_w6 : Network 2 5 5 := ⟨new_w6, part_w6, [⟨0, 0, 0⟩], true, true⟩
def netO_w6 : Network 2 5 5 := ⟨old_w6, part_w6, [⟨0, 0, 0⟩], true, true⟩
def reachO_w6 : List (Config 2 5 5) := [⟨0, 0, 0⟩, ⟨0, 2, 0⟩, ⟨0, 3, 0⟩, ⟨0, 4, 0⟩, ⟨2, 0, 0⟩, ⟨2, 2, 0⟩, ⟨2, 3, 0⟩, ⟨2, 4, 0⟩, ⟨3, 0, 0⟩, ⟨3, 2, 0⟩, ⟨3, 3, 0⟩, ⟨3, 4, 0⟩, ⟨4, 0, 0⟩, ⟨4, 2, 0⟩, ⟨4, 3, 0⟩, ⟨4, 4, 0⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w6 :
    Reach netN_w6 (⟨0, 0, 1⟩ : Config 2 5 5) ∧
      ¬ Reach netO_w6 (⟨0, 0, 1⟩ : Config 2 5 5) :=
  ⟨reach_of_trace netN_w6 [⟨0, 0, 0⟩, ⟨3, 0, 0⟩, ⟨2, 0, 0⟩, ⟨0, 0, 1⟩] _ (by decide),
   unreach_of_check netO_w6 reachO_w6 _ (by decide)⟩

def new_w8 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.conj (.read 2) (.read 1)) (.neg (.read 2))) 3 1)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.write 2 (.conj (.neg (.read 1)) (.disj (.read 0) (.constant true))) 3)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.write 1 (.conj (.read 1) (.neg (.read 0))) 0)
  | ⟨5, _⟩ => (.branch (.constant true) 1 5)
  | ⟨6, _⟩ => (.branch (.disj (.read 0) (.conj (.read 1) (.read 2))) 3 2)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w8 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.conj (.read 2) (.read 1)) (.neg (.read 2))) 1 3)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.write 2 (.conj (.neg (.read 1)) (.disj (.read 0) (.constant true))) 3)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.write 1 (.conj (.read 1) (.neg (.read 0))) 0)
  | ⟨5, _⟩ => (.branch (.constant true) 1 5)
  | ⟨6, _⟩ => (.branch (.disj (.read 0) (.conj (.read 1) (.read 2))) 3 2)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def part_w8 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.conj (.read 2) (.read 1)) (.neg (.read 2))) 3 1)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.write 2 (.conj (.neg (.read 1)) (.disj (.read 0) (.constant true))) 3)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.write 1 (.conj (.read 1) (.neg (.read 0))) 0)
  | ⟨5, _⟩ => (.branch (.constant true) 1 5)
  | ⟨6, _⟩ => (.branch (.disj (.read 0) (.conj (.read 1) (.read 2))) 3 2)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def netN_w8 : Network 3 7 7 := ⟨new_w8, part_w8, [⟨0, 0, 0⟩], true, true⟩
def netO_w8 : Network 3 7 7 := ⟨old_w8, part_w8, [⟨0, 0, 0⟩], true, true⟩
def reachO_w8 : List (Config 3 7 7) := [⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 3, 0⟩, ⟨3, 0, 0⟩, ⟨3, 1, 0⟩, ⟨3, 3, 0⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w8 :
    Reach netN_w8 (⟨1, 0, 0⟩ : Config 3 7 7) ∧
      ¬ Reach netO_w8 (⟨1, 0, 0⟩ : Config 3 7 7) :=
  ⟨reach_of_trace netN_w8 [⟨0, 0, 0⟩, ⟨1, 0, 0⟩] _ (by decide),
   unreach_of_check netO_w8 reachO_w8 _ (by decide)⟩

def new_w10 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.conj (.read 0) (.read 0))) 6 3)
  | ⟨1, _⟩ => (.branch (.neg (.read 0)) 1 3)
  | ⟨2, _⟩ => (.branch (.conj (.read 0) (.read 0)) 1 2)
  | ⟨3, _⟩ => (.branch (.read 0) 3 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 6)
  | ⟨5, _⟩ => (.jump 0)
  | ⟨6, _⟩ => (.branch (.neg (.read 0)) 1 4)
  | ⟨7, _⟩ => (.write 0 (.read 0) 0)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w10 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.conj (.read 0) (.read 0))) 6 3)
  | ⟨1, _⟩ => (.branch (.neg (.read 0)) 1 3)
  | ⟨2, _⟩ => (.branch (.conj (.read 0) (.read 0)) 1 2)
  | ⟨3, _⟩ => (.branch (.read 0) 3 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 6)
  | ⟨5, _⟩ => (.jump 0)
  | ⟨6, _⟩ => (.branch (.neg (.read 0)) 1 4)
  | ⟨7, _⟩ => (.write 0 (.read 0) 0)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w10 : LocalSimulation new_w10 old_w10 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w10 old_w10 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w10 old_w10 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w10 old_w10 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w10 old_w10 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w10 old_w10 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w10 old_w10 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w10 old_w10 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w10 old_w10 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w10 {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w10, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w10, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w10, right, roots, el, er⟩ ⟨old_w10, right, roots, el, er⟩ sim_w10
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w10l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.conj (.read 0) (.read 0))) 6 3)
  | ⟨1, _⟩ => (.branch (.neg (.read 0)) 1 3)
  | ⟨2, _⟩ => (.branch (.conj (.read 0) (.read 0)) 1 2)
  | ⟨3, _⟩ => (.branch (.read 0) 3 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 6)
  | ⟨5, _⟩ => (.jump 0)
  | ⟨6, _⟩ => (.branch (.neg (.read 0)) 1 4)
  | ⟨7, _⟩ => (.write 0 (.read 0) 0)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w10l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.conj (.read 0) (.read 0))) 6 3)
  | ⟨1, _⟩ => (.branch (.neg (.read 0)) 1 3)
  | ⟨2, _⟩ => (.branch (.conj (.read 0) (.read 0)) 1 2)
  | ⟨3, _⟩ => (.branch (.read 0) 3 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 6)
  | ⟨5, _⟩ => (.jump 0)
  | ⟨6, _⟩ => (.branch (.neg (.read 0)) 1 4)
  | ⟨7, _⟩ => (.write 0 (.read 0) 0)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w10l : LocalSimulation new_w10l old_w10l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w10l old_w10l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.conj (.conj (.read 0) (.read 0)) (.conj (.read 0) (.read 0))) 6 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w10l old_w10l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.neg (.read 0)) 1 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w10l old_w10l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.conj (.read 0) (.read 0)) 1 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w10l old_w10l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.read 0) 3 0 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w10l old_w10l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.read 0) 6 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w10l old_w10l ⟨5, by decide⟩ from learned_2_general _ _ 5 0 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w10l old_w10l ⟨6, by decide⟩ from learned_1_general _ _ 6 (.neg (.read 0)) 1 4 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w10l old_w10l ⟨7, by decide⟩ from learned_0_general _ _ 7 0 (.read 0) 0 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w10l {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w10l, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w10l, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w10l, right, roots, el, er⟩ ⟨old_w10l, right, roots, el, er⟩ sim_w10l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w11 : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 0)
  | ⟨1, _⟩ => (.jump 1)
  | ⟨2, _⟩ => (.write 0 (.constant false) 0)
  | ⟨3, _⟩ => (.atomicTestWrite (.conj (.read 0) (.read 1)) 0 (.constant false) 0 0)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨5, _⟩ => (.branch (.neg (.read 0)) 0 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w11 : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 0)
  | ⟨1, _⟩ => (.jump 1)
  | ⟨2, _⟩ => (.write 0 (.constant false) 0)
  | ⟨3, _⟩ => (.branch (.conj (.read 0) (.read 1)) 2 0)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨5, _⟩ => (.branch (.neg (.read 0)) 0 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w11 : LocalSimulation new_w11 old_w11 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w11 old_w11 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w11 old_w11 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w11 old_w11 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w11 old_w11 ⟨3, by decide⟩ from pc_fuse _ _ _ 2 _ _ _ _ _ rfl rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w11 old_w11 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w11 old_w11 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w11 {r : Nat} (right : Program 2 r) (roots : List (Config 2 6 r)) (el er : Bool)
    {s : Config 2 6 r} (h : Reach (⟨new_w11, right, roots, el, er⟩ : Network 2 6 r) s) :
    Reach (⟨old_w11, right, roots, el, er⟩ : Network 2 6 r) s :=
  reach_refinement ⟨new_w11, right, roots, el, er⟩ ⟨old_w11, right, roots, el, er⟩ sim_w11
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w11l : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 0)
  | ⟨1, _⟩ => (.jump 1)
  | ⟨2, _⟩ => (.write 0 (.constant false) 0)
  | ⟨3, _⟩ => (.atomicTestWrite (.conj (.read 0) (.read 1)) 0 (.constant false) 0 0)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨5, _⟩ => (.branch (.neg (.read 0)) 0 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w11l : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 0)
  | ⟨1, _⟩ => (.jump 1)
  | ⟨2, _⟩ => (.write 0 (.constant false) 0)
  | ⟨3, _⟩ => (.branch (.conj (.read 0) (.read 1)) 2 0)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨5, _⟩ => (.branch (.neg (.read 0)) 0 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w11l : LocalSimulation new_w11l old_w11l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w11l old_w11l ⟨0, by decide⟩ from learned_2_general _ _ 0 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w11l old_w11l ⟨1, by decide⟩ from learned_2_general _ _ 1 1 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w11l old_w11l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.constant false) 0 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w11l old_w11l ⟨3, by decide⟩ from learned_3_general _ _ 3 (.conj (.read 0) (.read 1)) 0 (.constant false) 0 0 2 rfl rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w11l old_w11l ⟨4, by decide⟩ from learned_2_general _ _ 4 2 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w11l old_w11l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.neg (.read 0)) 0 4 rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w11l {r : Nat} (right : Program 2 r) (roots : List (Config 2 6 r)) (el er : Bool)
    {s : Config 2 6 r} (h : Reach (⟨new_w11l, right, roots, el, er⟩ : Network 2 6 r) s) :
    Reach (⟨old_w11l, right, roots, el, er⟩ : Network 2 6 r) s :=
  reach_refinement ⟨new_w11l, right, roots, el, er⟩ ⟨old_w11l, right, roots, el, er⟩ sim_w11l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w12 : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.disj (.read 1) (.read 0))) 2)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 1) 0 (.neg (.disj (.read 1) (.read 0))) 2 3)
  | ⟨2, _⟩ => (.write 0 (.read 1) 0)
  | ⟨3, _⟩ => (.write 1 (.neg (.disj (.read 2) (.read 0))) 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 3)
  | ⟨5, _⟩ => (.branch (.disj (.conj (.read 0) (.read 1)) (.read 1)) 2 2)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w12 : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.disj (.read 1) (.read 0))) 2)
  | ⟨1, _⟩ => (.branch (.read 1) 0 3)
  | ⟨2, _⟩ => (.write 0 (.read 1) 0)
  | ⟨3, _⟩ => (.write 1 (.neg (.disj (.read 2) (.read 0))) 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 3)
  | ⟨5, _⟩ => (.branch (.disj (.conj (.read 0) (.read 1)) (.read 1)) 2 2)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w12 : LocalSimulation new_w12 old_w12 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w12 old_w12 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w12 old_w12 ⟨1, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w12 old_w12 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w12 old_w12 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w12 old_w12 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w12 old_w12 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w12 {r : Nat} (right : Program 3 r) (roots : List (Config 3 6 r)) (el er : Bool)
    {s : Config 3 6 r} (h : Reach (⟨new_w12, right, roots, el, er⟩ : Network 3 6 r) s) :
    Reach (⟨old_w12, right, roots, el, er⟩ : Network 3 6 r) s :=
  reach_refinement ⟨new_w12, right, roots, el, er⟩ ⟨old_w12, right, roots, el, er⟩ sim_w12
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w12l : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.disj (.read 1) (.read 0))) 2)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 1) 0 (.neg (.disj (.read 1) (.read 0))) 2 3)
  | ⟨2, _⟩ => (.write 0 (.read 1) 0)
  | ⟨3, _⟩ => (.write 1 (.neg (.disj (.read 2) (.read 0))) 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 3)
  | ⟨5, _⟩ => (.branch (.disj (.conj (.read 0) (.read 1)) (.read 1)) 2 2)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w12l : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.disj (.read 1) (.read 0))) 2)
  | ⟨1, _⟩ => (.branch (.read 1) 0 3)
  | ⟨2, _⟩ => (.write 0 (.read 1) 0)
  | ⟨3, _⟩ => (.write 1 (.neg (.disj (.read 2) (.read 0))) 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 3)
  | ⟨5, _⟩ => (.branch (.disj (.conj (.read 0) (.read 1)) (.read 1)) 2 2)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w12l : LocalSimulation new_w12l old_w12l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w12l old_w12l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.neg (.disj (.read 1) (.read 0))) 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w12l old_w12l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.read 1) 0 (.neg (.disj (.read 1) (.read 0))) 2 3 0 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w12l old_w12l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.read 1) 0 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w12l old_w12l ⟨3, by decide⟩ from learned_0_general _ _ 3 1 (.neg (.disj (.read 2) (.read 0))) 0 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w12l old_w12l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.read 0) 3 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w12l old_w12l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.disj (.conj (.read 0) (.read 1)) (.read 1)) 2 2 rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w12l {r : Nat} (right : Program 3 r) (roots : List (Config 3 6 r)) (el er : Bool)
    {s : Config 3 6 r} (h : Reach (⟨new_w12l, right, roots, el, er⟩ : Network 3 6 r) s) :
    Reach (⟨old_w12l, right, roots, el, er⟩ : Network 3 6 r) s :=
  reach_refinement ⟨new_w12l, right, roots, el, er⟩ ⟨old_w12l, right, roots, el, er⟩ sim_w12l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w13 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 1 0)
  | ⟨1, _⟩ => (.write 1 (.read 0) 1)
  | ⟨2, _⟩ => (.write 1 (.disj (.read 0) (.read 1)) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w13 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 1 0)
  | ⟨1, _⟩ => (.write 1 (.read 0) 1)
  | ⟨2, _⟩ => (.write 1 (.disj (.read 0) (.read 1)) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w13 : LocalSimulation new_w13 old_w13 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w13 old_w13 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w13 old_w13 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w13 old_w13 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w13 {r : Nat} (right : Program 2 r) (roots : List (Config 2 3 r)) (el er : Bool)
    {s : Config 2 3 r} (h : Reach (⟨new_w13, right, roots, el, er⟩ : Network 2 3 r) s) :
    Reach (⟨old_w13, right, roots, el, er⟩ : Network 2 3 r) s :=
  reach_refinement ⟨new_w13, right, roots, el, er⟩ ⟨old_w13, right, roots, el, er⟩ sim_w13
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w13l : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 1 0)
  | ⟨1, _⟩ => (.write 1 (.read 0) 1)
  | ⟨2, _⟩ => (.write 1 (.disj (.read 0) (.read 1)) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w13l : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 1 0)
  | ⟨1, _⟩ => (.write 1 (.read 0) 1)
  | ⟨2, _⟩ => (.write 1 (.disj (.read 0) (.read 1)) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w13l : LocalSimulation new_w13l old_w13l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w13l old_w13l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.read 0) 1 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w13l old_w13l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.read 0) 1 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w13l old_w13l ⟨2, by decide⟩ from learned_0_general _ _ 2 1 (.disj (.read 0) (.read 1)) 2 rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w13l {r : Nat} (right : Program 2 r) (roots : List (Config 2 3 r)) (el er : Bool)
    {s : Config 2 3 r} (h : Reach (⟨new_w13l, right, roots, el, er⟩ : Network 2 3 r) s) :
    Reach (⟨old_w13l, right, roots, el, er⟩ : Network 2 3 r) s :=
  reach_refinement ⟨new_w13l, right, roots, el, er⟩ ⟨old_w13l, right, roots, el, er⟩ sim_w13l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w14 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 0)) 7 5)
  | ⟨1, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨2, _⟩ => (.write 0 (.neg (.constant false)) 1)
  | ⟨3, _⟩ => (.write 0 (.constant true) 7)
  | ⟨4, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.constant true) 7 0)
  | ⟨5, _⟩ => (.branch (.disj (.read 0) (.neg (.read 0))) 4 4)
  | ⟨6, _⟩ => (.jump 4)
  | ⟨7, _⟩ => (.branch (.conj (.read 0) (.constant false)) 5 1)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w14 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 0)) 7 5)
  | ⟨1, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨2, _⟩ => (.write 0 (.neg (.constant false)) 1)
  | ⟨3, _⟩ => (.write 0 (.constant true) 7)
  | ⟨4, _⟩ => (.branch (.neg (.read 0)) 3 0)
  | ⟨5, _⟩ => (.branch (.disj (.read 0) (.neg (.read 0))) 4 4)
  | ⟨6, _⟩ => (.jump 4)
  | ⟨7, _⟩ => (.branch (.conj (.read 0) (.constant false)) 5 1)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w14 : LocalSimulation new_w14 old_w14 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w14 old_w14 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w14 old_w14 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w14 old_w14 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w14 old_w14 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w14 old_w14 ⟨4, by decide⟩ from pc_fuse _ _ _ 3 _ _ _ _ _ rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w14 old_w14 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w14 old_w14 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w14 old_w14 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w14 {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w14, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w14, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w14, right, roots, el, er⟩ ⟨old_w14, right, roots, el, er⟩ sim_w14
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w14l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 0)) 7 5)
  | ⟨1, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨2, _⟩ => (.write 0 (.neg (.constant false)) 1)
  | ⟨3, _⟩ => (.write 0 (.constant true) 7)
  | ⟨4, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.constant true) 7 0)
  | ⟨5, _⟩ => (.branch (.disj (.read 0) (.neg (.read 0))) 4 4)
  | ⟨6, _⟩ => (.jump 4)
  | ⟨7, _⟩ => (.branch (.conj (.read 0) (.constant false)) 5 1)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w14l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 0)) 7 5)
  | ⟨1, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨2, _⟩ => (.write 0 (.neg (.constant false)) 1)
  | ⟨3, _⟩ => (.write 0 (.constant true) 7)
  | ⟨4, _⟩ => (.branch (.neg (.read 0)) 3 0)
  | ⟨5, _⟩ => (.branch (.disj (.read 0) (.neg (.read 0))) 4 4)
  | ⟨6, _⟩ => (.jump 4)
  | ⟨7, _⟩ => (.branch (.conj (.read 0) (.constant false)) 5 1)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w14l : LocalSimulation new_w14l old_w14l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w14l old_w14l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.neg (.read 0)) 7 5 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w14l old_w14l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.neg (.read 0)) 1 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w14l old_w14l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.neg (.constant false)) 1 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w14l old_w14l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.constant true) 7 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w14l old_w14l ⟨4, by decide⟩ from learned_3_general _ _ 4 (.neg (.read 0)) 0 (.constant true) 7 0 3 rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w14l old_w14l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.disj (.read 0) (.neg (.read 0))) 4 4 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w14l old_w14l ⟨6, by decide⟩ from learned_2_general _ _ 6 4 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w14l old_w14l ⟨7, by decide⟩ from learned_1_general _ _ 7 (.conj (.read 0) (.constant false)) 5 1 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w14l {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w14l, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w14l, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w14l, right, roots, el, er⟩ ⟨old_w14l, right, roots, el, er⟩ sim_w14l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w18 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.disj (.constant true) (.neg (.read 0))) 1 (.disj (.neg (.read 2)) (.disj (.constant true) (.read 1))) 1 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 1 (.disj (.read 0) (.disj (.read 1) (.read 2))) 0)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.write 2 (.conj (.read 1) (.read 0)) 1)
  | ⟨5, _⟩ => (.atomicTestWrite (.read 2) 1 (.disj (.read 0) (.disj (.read 1) (.read 2))) 0 1)
  | ⟨6, _⟩ => (.write 1 (.disj (.neg (.read 2)) (.disj (.constant true) (.read 1))) 1)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w18 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.constant true) (.neg (.read 0))) 6 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 1 (.disj (.read 0) (.disj (.read 1) (.read 2))) 0)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.write 2 (.conj (.read 1) (.read 0)) 1)
  | ⟨5, _⟩ => (.branch (.read 2) 2 1)
  | ⟨6, _⟩ => (.write 1 (.disj (.neg (.read 2)) (.disj (.constant true) (.read 1))) 1)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w18 : LocalSimulation new_w18 old_w18 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w18 old_w18 ⟨0, by decide⟩ from pc_fuse _ _ _ 6 _ _ _ _ _ rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w18 old_w18 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w18 old_w18 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w18 old_w18 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w18 old_w18 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w18 old_w18 ⟨5, by decide⟩ from pc_fuse _ _ _ 2 _ _ _ _ _ rfl rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w18 old_w18 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w18 {r : Nat} (right : Program 3 r) (roots : List (Config 3 7 r)) (el er : Bool)
    {s : Config 3 7 r} (h : Reach (⟨new_w18, right, roots, el, er⟩ : Network 3 7 r) s) :
    Reach (⟨old_w18, right, roots, el, er⟩ : Network 3 7 r) s :=
  reach_refinement ⟨new_w18, right, roots, el, er⟩ ⟨old_w18, right, roots, el, er⟩ sim_w18
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w18l : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.disj (.constant true) (.neg (.read 0))) 1 (.disj (.neg (.read 2)) (.disj (.constant true) (.read 1))) 1 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 1 (.disj (.read 0) (.disj (.read 1) (.read 2))) 0)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.write 2 (.conj (.read 1) (.read 0)) 1)
  | ⟨5, _⟩ => (.atomicTestWrite (.read 2) 1 (.disj (.read 0) (.disj (.read 1) (.read 2))) 0 1)
  | ⟨6, _⟩ => (.write 1 (.disj (.neg (.read 2)) (.disj (.constant true) (.read 1))) 1)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w18l : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.constant true) (.neg (.read 0))) 6 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 1 (.disj (.read 0) (.disj (.read 1) (.read 2))) 0)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.write 2 (.conj (.read 1) (.read 0)) 1)
  | ⟨5, _⟩ => (.branch (.read 2) 2 1)
  | ⟨6, _⟩ => (.write 1 (.disj (.neg (.read 2)) (.disj (.constant true) (.read 1))) 1)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w18l : LocalSimulation new_w18l old_w18l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w18l old_w18l ⟨0, by decide⟩ from learned_3_general _ _ 0 (.disj (.constant true) (.neg (.read 0))) 1 (.disj (.neg (.read 2)) (.disj (.constant true) (.read 1))) 1 0 6 rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w18l old_w18l ⟨1, by decide⟩ from learned_4_general _ _ 1 rfl)
    | ⟨2, _⟩ => (show PcSim new_w18l old_w18l ⟨2, by decide⟩ from learned_0_general _ _ 2 1 (.disj (.read 0) (.disj (.read 1) (.read 2))) 0 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w18l old_w18l ⟨3, by decide⟩ from learned_4_general _ _ 3 rfl)
    | ⟨4, _⟩ => (show PcSim new_w18l old_w18l ⟨4, by decide⟩ from learned_0_general _ _ 4 2 (.conj (.read 1) (.read 0)) 1 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w18l old_w18l ⟨5, by decide⟩ from learned_3_general _ _ 5 (.read 2) 1 (.disj (.read 0) (.disj (.read 1) (.read 2))) 0 1 2 rfl rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w18l old_w18l ⟨6, by decide⟩ from learned_0_general _ _ 6 1 (.disj (.neg (.read 2)) (.disj (.constant true) (.read 1))) 1 rfl rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w18l {r : Nat} (right : Program 3 r) (roots : List (Config 3 7 r)) (el er : Bool)
    {s : Config 3 7 r} (h : Reach (⟨new_w18l, right, roots, el, er⟩ : Network 3 7 r) s) :
    Reach (⟨old_w18l, right, roots, el, er⟩ : Network 3 7 r) s :=
  reach_refinement ⟨new_w18l, right, roots, el, er⟩ ⟨old_w18l, right, roots, el, er⟩ sim_w18l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w22 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 1 3)
  | ⟨1, _⟩ => (.branch (.conj (.read 0) (.neg (.read 0))) 5 1)
  | ⟨2, _⟩ => (.write 1 (.neg (.read 0)) 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 3)
  | ⟨4, _⟩ => (.jump 1)
  | ⟨5, _⟩ => (.write 1 (.read 0) 2)
  | ⟨6, _⟩ => (.jump 3)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w22 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 1 3)
  | ⟨1, _⟩ => (.branch (.conj (.read 0) (.neg (.read 0))) 5 1)
  | ⟨2, _⟩ => (.write 1 (.neg (.read 0)) 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 3)
  | ⟨4, _⟩ => (.jump 1)
  | ⟨5, _⟩ => (.write 1 (.read 0) 2)
  | ⟨6, _⟩ => (.jump 3)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w22 : LocalSimulation new_w22 old_w22 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w22 old_w22 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w22 old_w22 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w22 old_w22 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w22 old_w22 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w22 old_w22 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w22 old_w22 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w22 old_w22 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w22 {r : Nat} (right : Program 2 r) (roots : List (Config 2 7 r)) (el er : Bool)
    {s : Config 2 7 r} (h : Reach (⟨new_w22, right, roots, el, er⟩ : Network 2 7 r) s) :
    Reach (⟨old_w22, right, roots, el, er⟩ : Network 2 7 r) s :=
  reach_refinement ⟨new_w22, right, roots, el, er⟩ ⟨old_w22, right, roots, el, er⟩ sim_w22
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w22l : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 1 3)
  | ⟨1, _⟩ => (.branch (.conj (.read 0) (.neg (.read 0))) 5 1)
  | ⟨2, _⟩ => (.write 1 (.neg (.read 0)) 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 3)
  | ⟨4, _⟩ => (.jump 1)
  | ⟨5, _⟩ => (.write 1 (.read 0) 2)
  | ⟨6, _⟩ => (.jump 3)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w22l : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 1 3)
  | ⟨1, _⟩ => (.branch (.conj (.read 0) (.neg (.read 0))) 5 1)
  | ⟨2, _⟩ => (.write 1 (.neg (.read 0)) 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 3)
  | ⟨4, _⟩ => (.jump 1)
  | ⟨5, _⟩ => (.write 1 (.read 0) 2)
  | ⟨6, _⟩ => (.jump 3)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w22l : LocalSimulation new_w22l old_w22l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w22l old_w22l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.read 1) 1 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w22l old_w22l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.conj (.read 0) (.neg (.read 0))) 5 1 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w22l old_w22l ⟨2, by decide⟩ from learned_0_general _ _ 2 1 (.neg (.read 0)) 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w22l old_w22l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.read 0) 3 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w22l old_w22l ⟨4, by decide⟩ from learned_2_general _ _ 4 1 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w22l old_w22l ⟨5, by decide⟩ from learned_0_general _ _ 5 1 (.read 0) 2 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w22l old_w22l ⟨6, by decide⟩ from learned_2_general _ _ 6 3 rfl rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w22l {r : Nat} (right : Program 2 r) (roots : List (Config 2 7 r)) (el er : Bool)
    {s : Config 2 7 r} (h : Reach (⟨new_w22l, right, roots, el, er⟩ : Network 2 7 r) s) :
    Reach (⟨old_w22l, right, roots, el, er⟩ : Network 2 7 r) s :=
  reach_refinement ⟨new_w22l, right, roots, el, er⟩ ⟨old_w22l, right, roots, el, er⟩ sim_w22l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w25 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 3)
  | ⟨1, _⟩ => (.write 1 (.read 1) 2)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 0) 1 (.neg (.neg (.read 1))) 2 2)
  | ⟨3, _⟩ => (.branch (.read 0) 2 1)
  | ⟨4, _⟩ => (.write 1 (.neg (.neg (.read 1))) 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w25 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 3)
  | ⟨1, _⟩ => (.write 1 (.read 1) 2)
  | ⟨2, _⟩ => (.branch (.read 0) 4 2)
  | ⟨3, _⟩ => (.branch (.read 0) 2 1)
  | ⟨4, _⟩ => (.write 1 (.neg (.neg (.read 1))) 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w25 : LocalSimulation new_w25 old_w25 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w25 old_w25 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w25 old_w25 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w25 old_w25 ⟨2, by decide⟩ from pc_fuse _ _ _ 4 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w25 old_w25 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w25 old_w25 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w25 {r : Nat} (right : Program 2 r) (roots : List (Config 2 5 r)) (el er : Bool)
    {s : Config 2 5 r} (h : Reach (⟨new_w25, right, roots, el, er⟩ : Network 2 5 r) s) :
    Reach (⟨old_w25, right, roots, el, er⟩ : Network 2 5 r) s :=
  reach_refinement ⟨new_w25, right, roots, el, er⟩ ⟨old_w25, right, roots, el, er⟩ sim_w25
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w25l : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 3)
  | ⟨1, _⟩ => (.write 1 (.read 1) 2)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 0) 1 (.neg (.neg (.read 1))) 2 2)
  | ⟨3, _⟩ => (.branch (.read 0) 2 1)
  | ⟨4, _⟩ => (.write 1 (.neg (.neg (.read 1))) 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w25l : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 3)
  | ⟨1, _⟩ => (.write 1 (.read 1) 2)
  | ⟨2, _⟩ => (.branch (.read 0) 4 2)
  | ⟨3, _⟩ => (.branch (.read 0) 2 1)
  | ⟨4, _⟩ => (.write 1 (.neg (.neg (.read 1))) 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w25l : LocalSimulation new_w25l old_w25l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w25l old_w25l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 1) 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w25l old_w25l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.read 1) 2 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w25l old_w25l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.read 0) 1 (.neg (.neg (.read 1))) 2 2 4 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w25l old_w25l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.read 0) 2 1 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w25l old_w25l ⟨4, by decide⟩ from learned_0_general _ _ 4 1 (.neg (.neg (.read 1))) 2 rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w25l {r : Nat} (right : Program 2 r) (roots : List (Config 2 5 r)) (el er : Bool)
    {s : Config 2 5 r} (h : Reach (⟨new_w25l, right, roots, el, er⟩ : Network 2 5 r) s) :
    Reach (⟨old_w25l, right, roots, el, er⟩ : Network 2 5 r) s :=
  reach_refinement ⟨new_w25l, right, roots, el, er⟩ ⟨old_w25l, right, roots, el, er⟩ sim_w25l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w27 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.constant true) 0)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 0) 1 (.neg (.read 0)) 5 0)
  | ⟨2, _⟩ => (.branch (.read 1) 6 0)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.jump 3)
  | ⟨5, _⟩ => (.write 0 (.disj (.neg (.read 0)) (.read 1)) 5)
  | ⟨6, _⟩ => (.write 1 (.neg (.read 0)) 5)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w27 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.read 1) (.neg (.read 0))) 6 3)
  | ⟨1, _⟩ => (.branch (.read 0) 6 0)
  | ⟨2, _⟩ => (.branch (.read 1) 6 0)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.jump 3)
  | ⟨5, _⟩ => (.write 0 (.disj (.neg (.read 0)) (.read 1)) 5)
  | ⟨6, _⟩ => (.write 1 (.neg (.read 0)) 5)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def part_w27 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.read 1) (.neg (.read 0))) 6 3)
  | ⟨1, _⟩ => (.branch (.read 0) 6 0)
  | ⟨2, _⟩ => (.branch (.read 1) 6 0)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.jump 3)
  | ⟨5, _⟩ => (.write 0 (.disj (.neg (.read 0)) (.read 1)) 5)
  | ⟨6, _⟩ => (.write 1 (.neg (.read 0)) 5)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def netN_w27 : Network 2 7 7 := ⟨new_w27, part_w27, [⟨0, 0, 0⟩], true, true⟩
def netO_w27 : Network 2 7 7 := ⟨old_w27, part_w27, [⟨0, 0, 0⟩], true, true⟩
def reachO_w27 : List (Config 2 7 7) := [⟨0, 0, 0⟩, ⟨0, 5, 2⟩, ⟨0, 5, 3⟩, ⟨0, 6, 0⟩, ⟨5, 0, 2⟩, ⟨5, 0, 3⟩, ⟨5, 5, 0⟩, ⟨5, 5, 1⟩, ⟨5, 5, 2⟩, ⟨5, 5, 3⟩, ⟨5, 6, 2⟩, ⟨5, 6, 3⟩, ⟨6, 0, 0⟩, ⟨6, 5, 2⟩, ⟨6, 5, 3⟩, ⟨6, 6, 0⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w27 :
    Reach netN_w27 (⟨0, 0, 1⟩ : Config 2 7 7) ∧
      ¬ Reach netO_w27 (⟨0, 0, 1⟩ : Config 2 7 7) :=
  ⟨reach_of_trace netN_w27 [⟨0, 0, 0⟩, ⟨0, 0, 1⟩] _ (by decide),
   unreach_of_check netO_w27 reachO_w27 _ (by decide)⟩

def new_w28 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.read 0) 1 (.neg (.conj (.read 0) (.read 0))) 5 2)
  | ⟨1, _⟩ => (.write 0 (.read 1) 7)
  | ⟨2, _⟩ => (.write 1 (.conj (.conj (.constant false) (.read 1)) (.conj (.read 0) (.constant false))) 7)
  | ⟨3, _⟩ => (.write 0 (.conj (.read 1) (.read 1)) 4)
  | ⟨4, _⟩ => (.write 1 (.read 1) 0)
  | ⟨5, _⟩ => (.write 1 (.neg (.conj (.read 0) (.read 0))) 5)
  | ⟨6, _⟩ => (.jump 6)
  | ⟨7, _⟩ => (.jump 0)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w28 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 5 2)
  | ⟨1, _⟩ => (.write 0 (.read 1) 7)
  | ⟨2, _⟩ => (.write 1 (.conj (.conj (.constant false) (.read 1)) (.conj (.read 0) (.constant false))) 7)
  | ⟨3, _⟩ => (.write 0 (.conj (.read 1) (.read 1)) 4)
  | ⟨4, _⟩ => (.write 1 (.read 1) 0)
  | ⟨5, _⟩ => (.write 1 (.neg (.conj (.read 0) (.read 0))) 5)
  | ⟨6, _⟩ => (.jump 6)
  | ⟨7, _⟩ => (.jump 0)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w28 : LocalSimulation new_w28 old_w28 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w28 old_w28 ⟨0, by decide⟩ from pc_fuse _ _ _ 5 _ _ _ _ _ rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w28 old_w28 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w28 old_w28 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w28 old_w28 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w28 old_w28 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w28 old_w28 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w28 old_w28 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w28 old_w28 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w28 {r : Nat} (right : Program 2 r) (roots : List (Config 2 8 r)) (el er : Bool)
    {s : Config 2 8 r} (h : Reach (⟨new_w28, right, roots, el, er⟩ : Network 2 8 r) s) :
    Reach (⟨old_w28, right, roots, el, er⟩ : Network 2 8 r) s :=
  reach_refinement ⟨new_w28, right, roots, el, er⟩ ⟨old_w28, right, roots, el, er⟩ sim_w28
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w28l : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.read 0) 1 (.neg (.conj (.read 0) (.read 0))) 5 2)
  | ⟨1, _⟩ => (.write 0 (.read 1) 7)
  | ⟨2, _⟩ => (.write 1 (.conj (.conj (.constant false) (.read 1)) (.conj (.read 0) (.constant false))) 7)
  | ⟨3, _⟩ => (.write 0 (.conj (.read 1) (.read 1)) 4)
  | ⟨4, _⟩ => (.write 1 (.read 1) 0)
  | ⟨5, _⟩ => (.write 1 (.neg (.conj (.read 0) (.read 0))) 5)
  | ⟨6, _⟩ => (.jump 6)
  | ⟨7, _⟩ => (.jump 0)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w28l : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 5 2)
  | ⟨1, _⟩ => (.write 0 (.read 1) 7)
  | ⟨2, _⟩ => (.write 1 (.conj (.conj (.constant false) (.read 1)) (.conj (.read 0) (.constant false))) 7)
  | ⟨3, _⟩ => (.write 0 (.conj (.read 1) (.read 1)) 4)
  | ⟨4, _⟩ => (.write 1 (.read 1) 0)
  | ⟨5, _⟩ => (.write 1 (.neg (.conj (.read 0) (.read 0))) 5)
  | ⟨6, _⟩ => (.jump 6)
  | ⟨7, _⟩ => (.jump 0)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w28l : LocalSimulation new_w28l old_w28l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w28l old_w28l ⟨0, by decide⟩ from learned_3_general _ _ 0 (.read 0) 1 (.neg (.conj (.read 0) (.read 0))) 5 2 5 rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w28l old_w28l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.read 1) 7 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w28l old_w28l ⟨2, by decide⟩ from learned_0_general _ _ 2 1 (.conj (.conj (.constant false) (.read 1)) (.conj (.read 0) (.constant false))) 7 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w28l old_w28l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.conj (.read 1) (.read 1)) 4 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w28l old_w28l ⟨4, by decide⟩ from learned_0_general _ _ 4 1 (.read 1) 0 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w28l old_w28l ⟨5, by decide⟩ from learned_0_general _ _ 5 1 (.neg (.conj (.read 0) (.read 0))) 5 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w28l old_w28l ⟨6, by decide⟩ from learned_2_general _ _ 6 6 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w28l old_w28l ⟨7, by decide⟩ from learned_2_general _ _ 7 0 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w28l {r : Nat} (right : Program 2 r) (roots : List (Config 2 8 r)) (el er : Bool)
    {s : Config 2 8 r} (h : Reach (⟨new_w28l, right, roots, el, er⟩ : Network 2 8 r) s) :
    Reach (⟨old_w28l, right, roots, el, er⟩ : Network 2 8 r) s :=
  reach_refinement ⟨new_w28l, right, roots, el, er⟩ ⟨old_w28l, right, roots, el, er⟩ sim_w28l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w29 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 7)
  | ⟨1, _⟩ => (.write 0 (.conj (.read 0) (.disj (.read 0) (.constant true))) 0)
  | ⟨2, _⟩ => (.write 0 (.read 0) 5)
  | ⟨3, _⟩ => (.branch (.neg (.read 0)) 4 5)
  | ⟨4, _⟩ => (.branch (.read 0) 3 0)
  | ⟨5, _⟩ => (.write 0 (.read 0) 1)
  | ⟨6, _⟩ => (.atomicTestWrite (.conj (.read 0) (.disj (.read 0) (.read 0))) 0 (.conj (.read 0) (.disj (.read 0) (.constant true))) 0 6)
  | ⟨7, _⟩ => (.branch (.neg (.read 0)) 3 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w29 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 7)
  | ⟨1, _⟩ => (.write 0 (.conj (.read 0) (.disj (.read 0) (.constant true))) 0)
  | ⟨2, _⟩ => (.write 0 (.read 0) 5)
  | ⟨3, _⟩ => (.branch (.neg (.read 0)) 4 5)
  | ⟨4, _⟩ => (.branch (.read 0) 3 0)
  | ⟨5, _⟩ => (.write 0 (.read 0) 1)
  | ⟨6, _⟩ => (.branch (.conj (.read 0) (.disj (.read 0) (.read 0))) 1 6)
  | ⟨7, _⟩ => (.branch (.neg (.read 0)) 3 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w29 : LocalSimulation new_w29 old_w29 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w29 old_w29 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w29 old_w29 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w29 old_w29 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w29 old_w29 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w29 old_w29 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w29 old_w29 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w29 old_w29 ⟨6, by decide⟩ from pc_fuse _ _ _ 1 _ _ _ _ _ rfl rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w29 old_w29 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w29 {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w29, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w29, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w29, right, roots, el, er⟩ ⟨old_w29, right, roots, el, er⟩ sim_w29
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w29l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 7)
  | ⟨1, _⟩ => (.write 0 (.conj (.read 0) (.disj (.read 0) (.constant true))) 0)
  | ⟨2, _⟩ => (.write 0 (.read 0) 5)
  | ⟨3, _⟩ => (.branch (.neg (.read 0)) 4 5)
  | ⟨4, _⟩ => (.branch (.read 0) 3 0)
  | ⟨5, _⟩ => (.write 0 (.read 0) 1)
  | ⟨6, _⟩ => (.atomicTestWrite (.conj (.read 0) (.disj (.read 0) (.read 0))) 0 (.conj (.read 0) (.disj (.read 0) (.constant true))) 0 6)
  | ⟨7, _⟩ => (.branch (.neg (.read 0)) 3 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w29l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 7)
  | ⟨1, _⟩ => (.write 0 (.conj (.read 0) (.disj (.read 0) (.constant true))) 0)
  | ⟨2, _⟩ => (.write 0 (.read 0) 5)
  | ⟨3, _⟩ => (.branch (.neg (.read 0)) 4 5)
  | ⟨4, _⟩ => (.branch (.read 0) 3 0)
  | ⟨5, _⟩ => (.write 0 (.read 0) 1)
  | ⟨6, _⟩ => (.branch (.conj (.read 0) (.disj (.read 0) (.read 0))) 1 6)
  | ⟨7, _⟩ => (.branch (.neg (.read 0)) 3 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w29l : LocalSimulation new_w29l old_w29l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w29l old_w29l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 0) 7 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w29l old_w29l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.conj (.read 0) (.disj (.read 0) (.constant true))) 0 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w29l old_w29l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.read 0) 5 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w29l old_w29l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.neg (.read 0)) 4 5 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w29l old_w29l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.read 0) 3 0 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w29l old_w29l ⟨5, by decide⟩ from learned_0_general _ _ 5 0 (.read 0) 1 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w29l old_w29l ⟨6, by decide⟩ from learned_3_general _ _ 6 (.conj (.read 0) (.disj (.read 0) (.read 0))) 0 (.conj (.read 0) (.disj (.read 0) (.constant true))) 0 6 1 rfl rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w29l old_w29l ⟨7, by decide⟩ from learned_1_general _ _ 7 (.neg (.read 0)) 3 4 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w29l {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w29l, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w29l, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w29l, right, roots, el, er⟩ ⟨old_w29l, right, roots, el, er⟩ sim_w29l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w30 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 1)
  | ⟨1, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 1) 0 (.neg (.read 0)) 1 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w30 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 1)
  | ⟨1, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨2, _⟩ => (.branch (.read 1) 1 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w30 : LocalSimulation new_w30 old_w30 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w30 old_w30 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w30 old_w30 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w30 old_w30 ⟨2, by decide⟩ from pc_fuse _ _ _ 1 _ _ _ _ _ rfl rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w30 {r : Nat} (right : Program 2 r) (roots : List (Config 2 3 r)) (el er : Bool)
    {s : Config 2 3 r} (h : Reach (⟨new_w30, right, roots, el, er⟩ : Network 2 3 r) s) :
    Reach (⟨old_w30, right, roots, el, er⟩ : Network 2 3 r) s :=
  reach_refinement ⟨new_w30, right, roots, el, er⟩ ⟨old_w30, right, roots, el, er⟩ sim_w30
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w30l : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 1)
  | ⟨1, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 1) 0 (.neg (.read 0)) 1 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w30l : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 1)
  | ⟨1, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨2, _⟩ => (.branch (.read 1) 1 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w30l : LocalSimulation new_w30l old_w30l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w30l old_w30l ⟨0, by decide⟩ from learned_2_general _ _ 0 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w30l old_w30l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.neg (.read 0)) 1 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w30l old_w30l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.read 1) 0 (.neg (.read 0)) 1 0 1 rfl rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w30l {r : Nat} (right : Program 2 r) (roots : List (Config 2 3 r)) (el er : Bool)
    {s : Config 2 3 r} (h : Reach (⟨new_w30l, right, roots, el, er⟩ : Network 2 3 r) s) :
    Reach (⟨old_w30l, right, roots, el, er⟩ : Network 2 3 r) s :=
  reach_refinement ⟨new_w30l, right, roots, el, er⟩ ⟨old_w30l, right, roots, el, er⟩ sim_w30l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w31 : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 1)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 0) 0 (.conj (.neg (.constant false)) (.conj (.read 0) (.read 0))) 1 0)
  | ⟨2, _⟩ => (.write 0 (.conj (.neg (.constant false)) (.conj (.read 0) (.read 0))) 1)
  | ⟨3, _⟩ => (.jump 2)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w31 : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 1)
  | ⟨1, _⟩ => (.branch (.read 0) 2 0)
  | ⟨2, _⟩ => (.write 0 (.conj (.neg (.constant false)) (.conj (.read 0) (.read 0))) 1)
  | ⟨3, _⟩ => (.jump 2)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w31 : LocalSimulation new_w31 old_w31 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w31 old_w31 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w31 old_w31 ⟨1, by decide⟩ from pc_fuse _ _ _ 2 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w31 old_w31 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w31 old_w31 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w31 {r : Nat} (right : Program 1 r) (roots : List (Config 1 4 r)) (el er : Bool)
    {s : Config 1 4 r} (h : Reach (⟨new_w31, right, roots, el, er⟩ : Network 1 4 r) s) :
    Reach (⟨old_w31, right, roots, el, er⟩ : Network 1 4 r) s :=
  reach_refinement ⟨new_w31, right, roots, el, er⟩ ⟨old_w31, right, roots, el, er⟩ sim_w31
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w31l : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 1)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 0) 0 (.conj (.neg (.constant false)) (.conj (.read 0) (.read 0))) 1 0)
  | ⟨2, _⟩ => (.write 0 (.conj (.neg (.constant false)) (.conj (.read 0) (.read 0))) 1)
  | ⟨3, _⟩ => (.jump 2)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w31l : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 1)
  | ⟨1, _⟩ => (.branch (.read 0) 2 0)
  | ⟨2, _⟩ => (.write 0 (.conj (.neg (.constant false)) (.conj (.read 0) (.read 0))) 1)
  | ⟨3, _⟩ => (.jump 2)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w31l : LocalSimulation new_w31l old_w31l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w31l old_w31l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 0) 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w31l old_w31l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.read 0) 0 (.conj (.neg (.constant false)) (.conj (.read 0) (.read 0))) 1 0 2 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w31l old_w31l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.conj (.neg (.constant false)) (.conj (.read 0) (.read 0))) 1 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w31l old_w31l ⟨3, by decide⟩ from learned_2_general _ _ 3 2 rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w31l {r : Nat} (right : Program 1 r) (roots : List (Config 1 4 r)) (el er : Bool)
    {s : Config 1 4 r} (h : Reach (⟨new_w31l, right, roots, el, er⟩ : Network 1 4 r) s) :
    Reach (⟨old_w31l, right, roots, el, er⟩ : Network 1 4 r) s :=
  reach_refinement ⟨new_w31l, right, roots, el, er⟩ ⟨old_w31l, right, roots, el, er⟩ sim_w31l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w32 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 3)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 1 (.read 1) 1)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w32 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 3)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 1 (.read 1) 1)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w32 : LocalSimulation new_w32 old_w32 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w32 old_w32 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w32 old_w32 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w32 old_w32 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w32 old_w32 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w32 {r : Nat} (right : Program 2 r) (roots : List (Config 2 4 r)) (el er : Bool)
    {s : Config 2 4 r} (h : Reach (⟨new_w32, right, roots, el, er⟩ : Network 2 4 r) s) :
    Reach (⟨old_w32, right, roots, el, er⟩ : Network 2 4 r) s :=
  reach_refinement ⟨new_w32, right, roots, el, er⟩ ⟨old_w32, right, roots, el, er⟩ sim_w32
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w32l : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 3)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 1 (.read 1) 1)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w32l : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 3)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 1 (.read 1) 1)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w32l : LocalSimulation new_w32l old_w32l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w32l old_w32l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 0) 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w32l old_w32l ⟨1, by decide⟩ from learned_4_general _ _ 1 rfl)
    | ⟨2, _⟩ => (show PcSim new_w32l old_w32l ⟨2, by decide⟩ from learned_0_general _ _ 2 1 (.read 1) 1 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w32l old_w32l ⟨3, by decide⟩ from learned_2_general _ _ 3 1 rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w32l {r : Nat} (right : Program 2 r) (roots : List (Config 2 4 r)) (el er : Bool)
    {s : Config 2 4 r} (h : Reach (⟨new_w32l, right, roots, el, er⟩ : Network 2 4 r) s) :
    Reach (⟨old_w32l, right, roots, el, er⟩ : Network 2 4 r) s :=
  reach_refinement ⟨new_w32l, right, roots, el, er⟩ ⟨old_w32l, right, roots, el, er⟩ sim_w32l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w37 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.read 1) (.read 1)) 3 3)
  | ⟨1, _⟩ => (.write 0 (.disj (.read 2) (.read 2)) 3)
  | ⟨2, _⟩ => (.branch (.constant true) 1 2)
  | ⟨3, _⟩ => (.jump 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w37 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.read 1) (.read 1)) 3 3)
  | ⟨1, _⟩ => (.write 0 (.disj (.read 2) (.read 2)) 3)
  | ⟨2, _⟩ => (.branch (.constant true) 1 2)
  | ⟨3, _⟩ => (.jump 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w37 : LocalSimulation new_w37 old_w37 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w37 old_w37 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w37 old_w37 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w37 old_w37 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w37 old_w37 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w37 {r : Nat} (right : Program 3 r) (roots : List (Config 3 4 r)) (el er : Bool)
    {s : Config 3 4 r} (h : Reach (⟨new_w37, right, roots, el, er⟩ : Network 3 4 r) s) :
    Reach (⟨old_w37, right, roots, el, er⟩ : Network 3 4 r) s :=
  reach_refinement ⟨new_w37, right, roots, el, er⟩ ⟨old_w37, right, roots, el, er⟩ sim_w37
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w37l : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.read 1) (.read 1)) 3 3)
  | ⟨1, _⟩ => (.write 0 (.disj (.read 2) (.read 2)) 3)
  | ⟨2, _⟩ => (.branch (.constant true) 1 2)
  | ⟨3, _⟩ => (.jump 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w37l : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.read 1) (.read 1)) 3 3)
  | ⟨1, _⟩ => (.write 0 (.disj (.read 2) (.read 2)) 3)
  | ⟨2, _⟩ => (.branch (.constant true) 1 2)
  | ⟨3, _⟩ => (.jump 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w37l : LocalSimulation new_w37l old_w37l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w37l old_w37l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.conj (.read 1) (.read 1)) 3 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w37l old_w37l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.disj (.read 2) (.read 2)) 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w37l old_w37l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.constant true) 1 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w37l old_w37l ⟨3, by decide⟩ from learned_2_general _ _ 3 3 rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w37l {r : Nat} (right : Program 3 r) (roots : List (Config 3 4 r)) (el er : Bool)
    {s : Config 3 4 r} (h : Reach (⟨new_w37l, right, roots, el, er⟩ : Network 3 4 r) s) :
    Reach (⟨old_w37l, right, roots, el, er⟩ : Network 3 4 r) s :=
  reach_refinement ⟨new_w37l, right, roots, el, er⟩ ⟨old_w37l, right, roots, el, er⟩ sim_w37l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w39 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.disj (.conj (.read 1) (.read 0)) (.neg (.read 0))) 1)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.branch (.constant true) 6 3)
  | ⟨4, _⟩ => (.atomicTestWrite (.neg (.read 1)) 1 (.neg (.disj (.read 0) (.read 1))) 3 5)
  | ⟨5, _⟩ => (.branch (.disj (.read 0) (.constant false)) 5 0)
  | ⟨6, _⟩ => (.write 1 (.neg (.disj (.read 0) (.read 1))) 3)
  | ⟨7, _⟩ => (.jump 6)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w39 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.disj (.conj (.read 1) (.read 0)) (.neg (.read 0))) 1)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.branch (.constant true) 6 3)
  | ⟨4, _⟩ => (.branch (.neg (.read 1)) 6 5)
  | ⟨5, _⟩ => (.branch (.disj (.read 0) (.constant false)) 5 0)
  | ⟨6, _⟩ => (.write 1 (.neg (.disj (.read 0) (.read 1))) 3)
  | ⟨7, _⟩ => (.jump 6)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w39 : LocalSimulation new_w39 old_w39 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w39 old_w39 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w39 old_w39 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w39 old_w39 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w39 old_w39 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w39 old_w39 ⟨4, by decide⟩ from pc_fuse _ _ _ 6 _ _ _ _ _ rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w39 old_w39 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w39 old_w39 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w39 old_w39 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w39 {r : Nat} (right : Program 2 r) (roots : List (Config 2 8 r)) (el er : Bool)
    {s : Config 2 8 r} (h : Reach (⟨new_w39, right, roots, el, er⟩ : Network 2 8 r) s) :
    Reach (⟨old_w39, right, roots, el, er⟩ : Network 2 8 r) s :=
  reach_refinement ⟨new_w39, right, roots, el, er⟩ ⟨old_w39, right, roots, el, er⟩ sim_w39
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w39l : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.disj (.conj (.read 1) (.read 0)) (.neg (.read 0))) 1)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.branch (.constant true) 6 3)
  | ⟨4, _⟩ => (.atomicTestWrite (.neg (.read 1)) 1 (.neg (.disj (.read 0) (.read 1))) 3 5)
  | ⟨5, _⟩ => (.branch (.disj (.read 0) (.constant false)) 5 0)
  | ⟨6, _⟩ => (.write 1 (.neg (.disj (.read 0) (.read 1))) 3)
  | ⟨7, _⟩ => (.jump 6)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w39l : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.disj (.conj (.read 1) (.read 0)) (.neg (.read 0))) 1)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.branch (.constant true) 6 3)
  | ⟨4, _⟩ => (.branch (.neg (.read 1)) 6 5)
  | ⟨5, _⟩ => (.branch (.disj (.read 0) (.constant false)) 5 0)
  | ⟨6, _⟩ => (.write 1 (.neg (.disj (.read 0) (.read 1))) 3)
  | ⟨7, _⟩ => (.jump 6)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w39l : LocalSimulation new_w39l old_w39l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w39l old_w39l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.disj (.conj (.read 1) (.read 0)) (.neg (.read 0))) 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w39l old_w39l ⟨1, by decide⟩ from learned_4_general _ _ 1 rfl)
    | ⟨2, _⟩ => (show PcSim new_w39l old_w39l ⟨2, by decide⟩ from learned_4_general _ _ 2 rfl)
    | ⟨3, _⟩ => (show PcSim new_w39l old_w39l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.constant true) 6 3 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w39l old_w39l ⟨4, by decide⟩ from learned_3_general _ _ 4 (.neg (.read 1)) 1 (.neg (.disj (.read 0) (.read 1))) 3 5 6 rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w39l old_w39l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.disj (.read 0) (.constant false)) 5 0 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w39l old_w39l ⟨6, by decide⟩ from learned_0_general _ _ 6 1 (.neg (.disj (.read 0) (.read 1))) 3 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w39l old_w39l ⟨7, by decide⟩ from learned_2_general _ _ 7 6 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w39l {r : Nat} (right : Program 2 r) (roots : List (Config 2 8 r)) (el er : Bool)
    {s : Config 2 8 r} (h : Reach (⟨new_w39l, right, roots, el, er⟩ : Network 2 8 r) s) :
    Reach (⟨old_w39l, right, roots, el, er⟩ : Network 2 8 r) s :=
  reach_refinement ⟨new_w39l, right, roots, el, er⟩ ⟨old_w39l, right, roots, el, er⟩ sim_w39l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w41 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.read 1) (.conj (.read 0) (.read 0))) 2)
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 1) (.read 1)) 0)
  | ⟨3, _⟩ => (.atomicTestWrite (.neg (.conj (.read 1) (.read 1))) 0 (.conj (.read 1) (.conj (.read 0) (.read 0))) 2 1)
  | ⟨4, _⟩ => (.write 1 (.conj (.conj (.read 1) (.read 1)) (.conj (.read 1) (.read 1))) 0)
  | ⟨5, _⟩ => (.write 0 (.read 0) 7)
  | ⟨6, _⟩ => (.write 0 (.disj (.read 0) (.neg (.read 1))) 5)
  | ⟨7, _⟩ => (.branch (.read 0) 7 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w41 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.read 1) (.conj (.read 0) (.read 0))) 2)
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 1) (.read 1)) 0)
  | ⟨3, _⟩ => (.branch (.neg (.conj (.read 1) (.read 1))) 0 1)
  | ⟨4, _⟩ => (.write 1 (.conj (.conj (.read 1) (.read 1)) (.conj (.read 1) (.read 1))) 0)
  | ⟨5, _⟩ => (.write 0 (.read 0) 7)
  | ⟨6, _⟩ => (.write 0 (.disj (.read 0) (.neg (.read 1))) 5)
  | ⟨7, _⟩ => (.branch (.read 0) 7 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w41 : LocalSimulation new_w41 old_w41 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w41 old_w41 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w41 old_w41 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w41 old_w41 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w41 old_w41 ⟨3, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w41 old_w41 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w41 old_w41 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w41 old_w41 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w41 old_w41 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w41 {r : Nat} (right : Program 2 r) (roots : List (Config 2 8 r)) (el er : Bool)
    {s : Config 2 8 r} (h : Reach (⟨new_w41, right, roots, el, er⟩ : Network 2 8 r) s) :
    Reach (⟨old_w41, right, roots, el, er⟩ : Network 2 8 r) s :=
  reach_refinement ⟨new_w41, right, roots, el, er⟩ ⟨old_w41, right, roots, el, er⟩ sim_w41
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w41l : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.read 1) (.conj (.read 0) (.read 0))) 2)
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 1) (.read 1)) 0)
  | ⟨3, _⟩ => (.atomicTestWrite (.neg (.conj (.read 1) (.read 1))) 0 (.conj (.read 1) (.conj (.read 0) (.read 0))) 2 1)
  | ⟨4, _⟩ => (.write 1 (.conj (.conj (.read 1) (.read 1)) (.conj (.read 1) (.read 1))) 0)
  | ⟨5, _⟩ => (.write 0 (.read 0) 7)
  | ⟨6, _⟩ => (.write 0 (.disj (.read 0) (.neg (.read 1))) 5)
  | ⟨7, _⟩ => (.branch (.read 0) 7 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w41l : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.read 1) (.conj (.read 0) (.read 0))) 2)
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 1) (.read 1)) 0)
  | ⟨3, _⟩ => (.branch (.neg (.conj (.read 1) (.read 1))) 0 1)
  | ⟨4, _⟩ => (.write 1 (.conj (.conj (.read 1) (.read 1)) (.conj (.read 1) (.read 1))) 0)
  | ⟨5, _⟩ => (.write 0 (.read 0) 7)
  | ⟨6, _⟩ => (.write 0 (.disj (.read 0) (.neg (.read 1))) 5)
  | ⟨7, _⟩ => (.branch (.read 0) 7 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w41l : LocalSimulation new_w41l old_w41l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w41l old_w41l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.conj (.read 1) (.conj (.read 0) (.read 0))) 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w41l old_w41l ⟨1, by decide⟩ from learned_2_general _ _ 1 4 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w41l old_w41l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.conj (.read 1) (.read 1)) 0 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w41l old_w41l ⟨3, by decide⟩ from learned_3_general _ _ 3 (.neg (.conj (.read 1) (.read 1))) 0 (.conj (.read 1) (.conj (.read 0) (.read 0))) 2 1 0 rfl rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w41l old_w41l ⟨4, by decide⟩ from learned_0_general _ _ 4 1 (.conj (.conj (.read 1) (.read 1)) (.conj (.read 1) (.read 1))) 0 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w41l old_w41l ⟨5, by decide⟩ from learned_0_general _ _ 5 0 (.read 0) 7 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w41l old_w41l ⟨6, by decide⟩ from learned_0_general _ _ 6 0 (.disj (.read 0) (.neg (.read 1))) 5 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w41l old_w41l ⟨7, by decide⟩ from learned_1_general _ _ 7 (.read 0) 7 7 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w41l {r : Nat} (right : Program 2 r) (roots : List (Config 2 8 r)) (el er : Bool)
    {s : Config 2 8 r} (h : Reach (⟨new_w41l, right, roots, el, er⟩ : Network 2 8 r) s) :
    Reach (⟨old_w41l, right, roots, el, er⟩ : Network 2 8 r) s :=
  reach_refinement ⟨new_w41l, right, roots, el, er⟩ ⟨old_w41l, right, roots, el, er⟩ sim_w41l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w43 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 1 2)
  | ⟨1, _⟩ => (.write 1 (.neg (.neg (.read 2))) 3)
  | ⟨2, _⟩ => (.write 1 (.read 2) 6)
  | ⟨3, _⟩ => (.write 2 (.read 2) 5)
  | ⟨4, _⟩ => (.branch (.disj (.neg (.read 0)) (.read 1)) 0 0)
  | ⟨5, _⟩ => (.atomicTestWrite (.conj (.read 0) (.conj (.read 2) (.read 1))) 2 (.read 2) 5 0)
  | ⟨6, _⟩ => (.atomicTestWrite (.conj (.conj (.read 2) (.read 1)) (.read 1)) 1 (.neg (.neg (.read 2))) 3 6)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w43 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 1 2)
  | ⟨1, _⟩ => (.write 1 (.neg (.neg (.read 2))) 3)
  | ⟨2, _⟩ => (.write 1 (.read 2) 6)
  | ⟨3, _⟩ => (.write 2 (.read 2) 5)
  | ⟨4, _⟩ => (.branch (.disj (.neg (.read 0)) (.read 1)) 0 0)
  | ⟨5, _⟩ => (.branch (.conj (.read 0) (.conj (.read 2) (.read 1))) 3 0)
  | ⟨6, _⟩ => (.branch (.conj (.conj (.read 2) (.read 1)) (.read 1)) 1 6)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w43 : LocalSimulation new_w43 old_w43 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w43 old_w43 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w43 old_w43 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w43 old_w43 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w43 old_w43 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w43 old_w43 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w43 old_w43 ⟨5, by decide⟩ from pc_fuse _ _ _ 3 _ _ _ _ _ rfl rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w43 old_w43 ⟨6, by decide⟩ from pc_fuse _ _ _ 1 _ _ _ _ _ rfl rfl rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w43 {r : Nat} (right : Program 3 r) (roots : List (Config 3 7 r)) (el er : Bool)
    {s : Config 3 7 r} (h : Reach (⟨new_w43, right, roots, el, er⟩ : Network 3 7 r) s) :
    Reach (⟨old_w43, right, roots, el, er⟩ : Network 3 7 r) s :=
  reach_refinement ⟨new_w43, right, roots, el, er⟩ ⟨old_w43, right, roots, el, er⟩ sim_w43
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w43l : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 1 2)
  | ⟨1, _⟩ => (.write 1 (.neg (.neg (.read 2))) 3)
  | ⟨2, _⟩ => (.write 1 (.read 2) 6)
  | ⟨3, _⟩ => (.write 2 (.read 2) 5)
  | ⟨4, _⟩ => (.branch (.disj (.neg (.read 0)) (.read 1)) 0 0)
  | ⟨5, _⟩ => (.atomicTestWrite (.conj (.read 0) (.conj (.read 2) (.read 1))) 2 (.read 2) 5 0)
  | ⟨6, _⟩ => (.atomicTestWrite (.conj (.conj (.read 2) (.read 1)) (.read 1)) 1 (.neg (.neg (.read 2))) 3 6)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w43l : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 1 2)
  | ⟨1, _⟩ => (.write 1 (.neg (.neg (.read 2))) 3)
  | ⟨2, _⟩ => (.write 1 (.read 2) 6)
  | ⟨3, _⟩ => (.write 2 (.read 2) 5)
  | ⟨4, _⟩ => (.branch (.disj (.neg (.read 0)) (.read 1)) 0 0)
  | ⟨5, _⟩ => (.branch (.conj (.read 0) (.conj (.read 2) (.read 1))) 3 0)
  | ⟨6, _⟩ => (.branch (.conj (.conj (.read 2) (.read 1)) (.read 1)) 1 6)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w43l : LocalSimulation new_w43l old_w43l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w43l old_w43l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.read 1) 1 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w43l old_w43l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.neg (.neg (.read 2))) 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w43l old_w43l ⟨2, by decide⟩ from learned_0_general _ _ 2 1 (.read 2) 6 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w43l old_w43l ⟨3, by decide⟩ from learned_0_general _ _ 3 2 (.read 2) 5 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w43l old_w43l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.disj (.neg (.read 0)) (.read 1)) 0 0 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w43l old_w43l ⟨5, by decide⟩ from learned_3_general _ _ 5 (.conj (.read 0) (.conj (.read 2) (.read 1))) 2 (.read 2) 5 0 3 rfl rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w43l old_w43l ⟨6, by decide⟩ from learned_3_general _ _ 6 (.conj (.conj (.read 2) (.read 1)) (.read 1)) 1 (.neg (.neg (.read 2))) 3 6 1 rfl rfl rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w43l {r : Nat} (right : Program 3 r) (roots : List (Config 3 7 r)) (el er : Bool)
    {s : Config 3 7 r} (h : Reach (⟨new_w43l, right, roots, el, er⟩ : Network 3 7 r) s) :
    Reach (⟨old_w43l, right, roots, el, er⟩ : Network 3 7 r) s :=
  reach_refinement ⟨new_w43l, right, roots, el, er⟩ ⟨old_w43l, right, roots, el, er⟩ sim_w43l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w46 : Program 3 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.constant true) 3)
  | ⟨1, _⟩ => (.write 0 (.read 2) 4)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 1) 2 (.neg (.read 1)) 1 1)
  | ⟨3, _⟩ => (.write 2 (.neg (.read 1)) 1)
  | ⟨4, _⟩ => (.atomicTestWrite (.read 1) 2 (.neg (.read 1)) 1 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w46 : Program 3 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.constant true) 3)
  | ⟨1, _⟩ => (.write 0 (.read 2) 4)
  | ⟨2, _⟩ => (.branch (.read 1) 3 1)
  | ⟨3, _⟩ => (.write 2 (.neg (.read 1)) 1)
  | ⟨4, _⟩ => (.branch (.read 1) 3 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w46 : LocalSimulation new_w46 old_w46 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w46 old_w46 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w46 old_w46 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w46 old_w46 ⟨2, by decide⟩ from pc_fuse _ _ _ 3 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w46 old_w46 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w46 old_w46 ⟨4, by decide⟩ from pc_fuse _ _ _ 3 _ _ _ _ _ rfl rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w46 {r : Nat} (right : Program 3 r) (roots : List (Config 3 5 r)) (el er : Bool)
    {s : Config 3 5 r} (h : Reach (⟨new_w46, right, roots, el, er⟩ : Network 3 5 r) s) :
    Reach (⟨old_w46, right, roots, el, er⟩ : Network 3 5 r) s :=
  reach_refinement ⟨new_w46, right, roots, el, er⟩ ⟨old_w46, right, roots, el, er⟩ sim_w46
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w46l : Program 3 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.constant true) 3)
  | ⟨1, _⟩ => (.write 0 (.read 2) 4)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 1) 2 (.neg (.read 1)) 1 1)
  | ⟨3, _⟩ => (.write 2 (.neg (.read 1)) 1)
  | ⟨4, _⟩ => (.atomicTestWrite (.read 1) 2 (.neg (.read 1)) 1 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w46l : Program 3 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.constant true) 3)
  | ⟨1, _⟩ => (.write 0 (.read 2) 4)
  | ⟨2, _⟩ => (.branch (.read 1) 3 1)
  | ⟨3, _⟩ => (.write 2 (.neg (.read 1)) 1)
  | ⟨4, _⟩ => (.branch (.read 1) 3 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w46l : LocalSimulation new_w46l old_w46l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w46l old_w46l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.constant true) 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w46l old_w46l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.read 2) 4 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w46l old_w46l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.read 1) 2 (.neg (.read 1)) 1 1 3 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w46l old_w46l ⟨3, by decide⟩ from learned_0_general _ _ 3 2 (.neg (.read 1)) 1 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w46l old_w46l ⟨4, by decide⟩ from learned_3_general _ _ 4 (.read 1) 2 (.neg (.read 1)) 1 2 3 rfl rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w46l {r : Nat} (right : Program 3 r) (roots : List (Config 3 5 r)) (el er : Bool)
    {s : Config 3 5 r} (h : Reach (⟨new_w46l, right, roots, el, er⟩ : Network 3 5 r) s) :
    Reach (⟨old_w46l, right, roots, el, er⟩ : Network 3 5 r) s :=
  reach_refinement ⟨new_w46l, right, roots, el, er⟩ ⟨old_w46l, right, roots, el, er⟩ sim_w46l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w47 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 2)
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.write 0 (.neg (.neg (.constant true))) 1)
  | ⟨4, _⟩ => (.write 0 (.neg (.neg (.read 0))) 2)
  | ⟨5, _⟩ => (.write 0 (.disj (.conj (.read 0) (.read 0)) (.disj (.constant false) (.read 0))) 0)
  | ⟨6, _⟩ => (.write 0 (.read 0) 2)
  | ⟨7, _⟩ => (.atomicTestWrite (.read 0) 0 (.disj (.conj (.read 0) (.read 0)) (.disj (.constant false) (.read 0))) 0 1)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w47 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 2)
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.write 0 (.neg (.neg (.constant true))) 1)
  | ⟨4, _⟩ => (.write 0 (.neg (.neg (.read 0))) 2)
  | ⟨5, _⟩ => (.write 0 (.disj (.conj (.read 0) (.read 0)) (.disj (.constant false) (.read 0))) 0)
  | ⟨6, _⟩ => (.write 0 (.read 0) 2)
  | ⟨7, _⟩ => (.branch (.read 0) 5 1)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w47 : LocalSimulation new_w47 old_w47 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w47 old_w47 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w47 old_w47 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w47 old_w47 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w47 old_w47 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w47 old_w47 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w47 old_w47 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w47 old_w47 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w47 old_w47 ⟨7, by decide⟩ from pc_fuse _ _ _ 5 _ _ _ _ _ rfl rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w47 {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w47, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w47, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w47, right, roots, el, er⟩ ⟨old_w47, right, roots, el, er⟩ sim_w47
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w47l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 2)
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.write 0 (.neg (.neg (.constant true))) 1)
  | ⟨4, _⟩ => (.write 0 (.neg (.neg (.read 0))) 2)
  | ⟨5, _⟩ => (.write 0 (.disj (.conj (.read 0) (.read 0)) (.disj (.constant false) (.read 0))) 0)
  | ⟨6, _⟩ => (.write 0 (.read 0) 2)
  | ⟨7, _⟩ => (.atomicTestWrite (.read 0) 0 (.disj (.conj (.read 0) (.read 0)) (.disj (.constant false) (.read 0))) 0 1)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w47l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 2)
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.write 0 (.neg (.neg (.constant true))) 1)
  | ⟨4, _⟩ => (.write 0 (.neg (.neg (.read 0))) 2)
  | ⟨5, _⟩ => (.write 0 (.disj (.conj (.read 0) (.read 0)) (.disj (.constant false) (.read 0))) 0)
  | ⟨6, _⟩ => (.write 0 (.read 0) 2)
  | ⟨7, _⟩ => (.branch (.read 0) 5 1)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w47l : LocalSimulation new_w47l old_w47l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w47l old_w47l ⟨0, by decide⟩ from learned_2_general _ _ 0 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w47l old_w47l ⟨1, by decide⟩ from learned_2_general _ _ 1 4 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w47l old_w47l ⟨2, by decide⟩ from learned_4_general _ _ 2 rfl)
    | ⟨3, _⟩ => (show PcSim new_w47l old_w47l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.neg (.neg (.constant true))) 1 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w47l old_w47l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.neg (.neg (.read 0))) 2 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w47l old_w47l ⟨5, by decide⟩ from learned_0_general _ _ 5 0 (.disj (.conj (.read 0) (.read 0)) (.disj (.constant false) (.read 0))) 0 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w47l old_w47l ⟨6, by decide⟩ from learned_0_general _ _ 6 0 (.read 0) 2 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w47l old_w47l ⟨7, by decide⟩ from learned_3_general _ _ 7 (.read 0) 0 (.disj (.conj (.read 0) (.read 0)) (.disj (.constant false) (.read 0))) 0 1 5 rfl rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w47l {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w47l, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w47l, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w47l, right, roots, el, er⟩ ⟨old_w47l, right, roots, el, er⟩ sim_w47l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w48 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant false) 1 5)
  | ⟨1, _⟩ => (.jump 5)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.neg (.read 0)) 2 0)
  | ⟨4, _⟩ => (.write 0 (.neg (.read 0)) 2)
  | ⟨5, _⟩ => .halt
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w48 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant false) 1 5)
  | ⟨1, _⟩ => (.jump 5)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.branch (.neg (.read 0)) 4 0)
  | ⟨4, _⟩ => (.write 0 (.neg (.read 0)) 2)
  | ⟨5, _⟩ => .halt
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w48 : LocalSimulation new_w48 old_w48 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w48 old_w48 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w48 old_w48 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w48 old_w48 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w48 old_w48 ⟨3, by decide⟩ from pc_fuse _ _ _ 4 _ _ _ _ _ rfl rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w48 old_w48 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w48 old_w48 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w48 {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w48, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w48, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w48, right, roots, el, er⟩ ⟨old_w48, right, roots, el, er⟩ sim_w48
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w48l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant false) 1 5)
  | ⟨1, _⟩ => (.jump 5)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.neg (.read 0)) 2 0)
  | ⟨4, _⟩ => (.write 0 (.neg (.read 0)) 2)
  | ⟨5, _⟩ => .halt
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w48l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant false) 1 5)
  | ⟨1, _⟩ => (.jump 5)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.branch (.neg (.read 0)) 4 0)
  | ⟨4, _⟩ => (.write 0 (.neg (.read 0)) 2)
  | ⟨5, _⟩ => .halt
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w48l : LocalSimulation new_w48l old_w48l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w48l old_w48l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.constant false) 1 5 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w48l old_w48l ⟨1, by decide⟩ from learned_2_general _ _ 1 5 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w48l old_w48l ⟨2, by decide⟩ from learned_4_general _ _ 2 rfl)
    | ⟨3, _⟩ => (show PcSim new_w48l old_w48l ⟨3, by decide⟩ from learned_3_general _ _ 3 (.neg (.read 0)) 0 (.neg (.read 0)) 2 0 4 rfl rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w48l old_w48l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.neg (.read 0)) 2 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w48l old_w48l ⟨5, by decide⟩ from learned_4_general _ _ 5 rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w48l {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w48l, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w48l, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w48l, right, roots, el, er⟩ ⟨old_w48l, right, roots, el, er⟩ sim_w48l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w49 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.conj (.read 1) (.conj (.read 2) (.read 0))) 5)
  | ⟨1, _⟩ => (.branch (.read 2) 2 5)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 1) 2 (.conj (.read 1) (.conj (.read 2) (.read 0))) 5 7)
  | ⟨3, _⟩ => (.write 1 (.disj (.neg (.read 2)) (.read 1)) 2)
  | ⟨4, _⟩ => (.jump 7)
  | ⟨5, _⟩ => (.atomicTestWrite (.read 0) 2 (.conj (.read 1) (.conj (.read 2) (.read 0))) 5 6)
  | ⟨6, _⟩ => (.jump 3)
  | ⟨7, _⟩ => (.branch (.conj (.neg (.read 0)) (.neg (.constant true))) 2 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w49 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.conj (.read 1) (.conj (.read 2) (.read 0))) 5)
  | ⟨1, _⟩ => (.branch (.read 2) 2 5)
  | ⟨2, _⟩ => (.branch (.read 1) 0 7)
  | ⟨3, _⟩ => (.write 1 (.disj (.neg (.read 2)) (.read 1)) 2)
  | ⟨4, _⟩ => (.jump 7)
  | ⟨5, _⟩ => (.branch (.read 0) 0 6)
  | ⟨6, _⟩ => (.jump 3)
  | ⟨7, _⟩ => (.branch (.conj (.neg (.read 0)) (.neg (.constant true))) 2 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w49 : LocalSimulation new_w49 old_w49 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w49 old_w49 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w49 old_w49 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w49 old_w49 ⟨2, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w49 old_w49 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w49 old_w49 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w49 old_w49 ⟨5, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w49 old_w49 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w49 old_w49 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w49 {r : Nat} (right : Program 3 r) (roots : List (Config 3 8 r)) (el er : Bool)
    {s : Config 3 8 r} (h : Reach (⟨new_w49, right, roots, el, er⟩ : Network 3 8 r) s) :
    Reach (⟨old_w49, right, roots, el, er⟩ : Network 3 8 r) s :=
  reach_refinement ⟨new_w49, right, roots, el, er⟩ ⟨old_w49, right, roots, el, er⟩ sim_w49
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w49l : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.conj (.read 1) (.conj (.read 2) (.read 0))) 5)
  | ⟨1, _⟩ => (.branch (.read 2) 2 5)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 1) 2 (.conj (.read 1) (.conj (.read 2) (.read 0))) 5 7)
  | ⟨3, _⟩ => (.write 1 (.disj (.neg (.read 2)) (.read 1)) 2)
  | ⟨4, _⟩ => (.jump 7)
  | ⟨5, _⟩ => (.atomicTestWrite (.read 0) 2 (.conj (.read 1) (.conj (.read 2) (.read 0))) 5 6)
  | ⟨6, _⟩ => (.jump 3)
  | ⟨7, _⟩ => (.branch (.conj (.neg (.read 0)) (.neg (.constant true))) 2 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w49l : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.conj (.read 1) (.conj (.read 2) (.read 0))) 5)
  | ⟨1, _⟩ => (.branch (.read 2) 2 5)
  | ⟨2, _⟩ => (.branch (.read 1) 0 7)
  | ⟨3, _⟩ => (.write 1 (.disj (.neg (.read 2)) (.read 1)) 2)
  | ⟨4, _⟩ => (.jump 7)
  | ⟨5, _⟩ => (.branch (.read 0) 0 6)
  | ⟨6, _⟩ => (.jump 3)
  | ⟨7, _⟩ => (.branch (.conj (.neg (.read 0)) (.neg (.constant true))) 2 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w49l : LocalSimulation new_w49l old_w49l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w49l old_w49l ⟨0, by decide⟩ from learned_0_general _ _ 0 2 (.conj (.read 1) (.conj (.read 2) (.read 0))) 5 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w49l old_w49l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.read 2) 2 5 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w49l old_w49l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.read 1) 2 (.conj (.read 1) (.conj (.read 2) (.read 0))) 5 7 0 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w49l old_w49l ⟨3, by decide⟩ from learned_0_general _ _ 3 1 (.disj (.neg (.read 2)) (.read 1)) 2 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w49l old_w49l ⟨4, by decide⟩ from learned_2_general _ _ 4 7 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w49l old_w49l ⟨5, by decide⟩ from learned_3_general _ _ 5 (.read 0) 2 (.conj (.read 1) (.conj (.read 2) (.read 0))) 5 6 0 rfl rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w49l old_w49l ⟨6, by decide⟩ from learned_2_general _ _ 6 3 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w49l old_w49l ⟨7, by decide⟩ from learned_1_general _ _ 7 (.conj (.neg (.read 0)) (.neg (.constant true))) 2 2 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w49l {r : Nat} (right : Program 3 r) (roots : List (Config 3 8 r)) (el er : Bool)
    {s : Config 3 8 r} (h : Reach (⟨new_w49l, right, roots, el, er⟩ : Network 3 8 r) s) :
    Reach (⟨old_w49l, right, roots, el, er⟩ : Network 3 8 r) s :=
  reach_refinement ⟨new_w49l, right, roots, el, er⟩ ⟨old_w49l, right, roots, el, er⟩ sim_w49l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w54 : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.write 0 (.disj (.read 0) (.disj (.read 0) (.read 0))) 1)
  | ⟨2, _⟩ => (.write 0 (.read 0) 0)
  | ⟨3, _⟩ => (.write 0 (.read 0) 0)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w54 : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 2)
  | ⟨1, _⟩ => (.write 0 (.disj (.read 0) (.disj (.read 0) (.read 0))) 1)
  | ⟨2, _⟩ => (.write 0 (.read 0) 0)
  | ⟨3, _⟩ => (.write 0 (.read 0) 0)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def part_w54 : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.write 0 (.disj (.read 0) (.disj (.read 0) (.read 0))) 1)
  | ⟨2, _⟩ => (.write 0 (.read 0) 0)
  | ⟨3, _⟩ => (.write 0 (.read 0) 0)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def netN_w54 : Network 1 4 4 := ⟨new_w54, part_w54, [⟨0, 0, 0⟩], true, true⟩
def netO_w54 : Network 1 4 4 := ⟨old_w54, part_w54, [⟨0, 0, 0⟩], true, true⟩
def reachO_w54 : List (Config 1 4 4) := [⟨0, 0, 0⟩, ⟨0, 3, 0⟩, ⟨2, 0, 0⟩, ⟨2, 3, 0⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w54 :
    Reach netN_w54 (⟨3, 0, 0⟩ : Config 1 4 4) ∧
      ¬ Reach netO_w54 (⟨3, 0, 0⟩ : Config 1 4 4) :=
  ⟨reach_of_trace netN_w54 [⟨0, 0, 0⟩, ⟨3, 0, 0⟩] _ (by decide),
   unreach_of_check netO_w54 reachO_w54 _ (by decide)⟩

def new_w56 : Program 3 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.write 2 (.read 1) 4)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 2) 2 (.read 1) 4 0)
  | ⟨3, _⟩ => (.write 2 (.read 0) 1)
  | ⟨4, _⟩ => (.branch (.read 1) 1 4)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w56 : Program 3 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.write 2 (.read 1) 4)
  | ⟨2, _⟩ => (.branch (.read 2) 1 0)
  | ⟨3, _⟩ => (.write 2 (.read 0) 1)
  | ⟨4, _⟩ => (.branch (.read 1) 4 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def part_w56 : Program 3 1 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.constant true) 0)
  | ⟨n + 1, h⟩ => absurd h (by omega)

def netN_w56 : Network 3 5 1 := ⟨new_w56, part_w56, [⟨0, 0, 0⟩], true, true⟩
def netO_w56 : Network 3 5 1 := ⟨old_w56, part_w56, [⟨0, 0, 0⟩], true, true⟩
def reachO_w56 : List (Config 3 5 1) := [⟨0, 0, 0⟩, ⟨0, 0, 2⟩, ⟨1, 0, 0⟩, ⟨1, 0, 2⟩, ⟨3, 0, 0⟩, ⟨3, 0, 2⟩, ⟨4, 0, 0⟩, ⟨4, 0, 2⟩, ⟨4, 0, 6⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w56 :
    Reach netN_w56 (⟨1, 0, 6⟩ : Config 3 5 1) ∧
      ¬ Reach netO_w56 (⟨1, 0, 6⟩ : Config 3 5 1) :=
  ⟨reach_of_trace netN_w56 [⟨0, 0, 0⟩, ⟨3, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 2⟩, ⟨4, 0, 6⟩, ⟨1, 0, 6⟩] _ (by decide),
   unreach_of_check netO_w56 reachO_w56 _ (by decide)⟩

def new_w60 : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.disj (.neg (.read 0)) (.conj (.read 0) (.read 0))) 0 (.conj (.disj (.read 0) (.read 0)) (.read 0)) 3 1)
  | ⟨1, _⟩ => (.write 0 (.conj (.disj (.read 0) (.read 0)) (.read 0)) 3)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.atomicTestWrite (.disj (.neg (.read 0)) (.disj (.read 0) (.read 0))) 0 (.read 0) 1 4)
  | ⟨4, _⟩ => (.write 0 (.read 0) 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w60 : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.neg (.read 0)) (.conj (.read 0) (.read 0))) 1 1)
  | ⟨1, _⟩ => (.write 0 (.conj (.disj (.read 0) (.read 0)) (.read 0)) 3)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.branch (.disj (.neg (.read 0)) (.disj (.read 0) (.read 0))) 4 4)
  | ⟨4, _⟩ => (.write 0 (.read 0) 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w60 : LocalSimulation new_w60 old_w60 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w60 old_w60 ⟨0, by decide⟩ from pc_fuse _ _ _ 1 _ _ _ _ _ rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w60 old_w60 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w60 old_w60 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w60 old_w60 ⟨3, by decide⟩ from pc_fuse _ _ _ 4 _ _ _ _ _ rfl rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w60 old_w60 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w60 {r : Nat} (right : Program 1 r) (roots : List (Config 1 5 r)) (el er : Bool)
    {s : Config 1 5 r} (h : Reach (⟨new_w60, right, roots, el, er⟩ : Network 1 5 r) s) :
    Reach (⟨old_w60, right, roots, el, er⟩ : Network 1 5 r) s :=
  reach_refinement ⟨new_w60, right, roots, el, er⟩ ⟨old_w60, right, roots, el, er⟩ sim_w60
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w60l : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.disj (.neg (.read 0)) (.conj (.read 0) (.read 0))) 0 (.conj (.disj (.read 0) (.read 0)) (.read 0)) 3 1)
  | ⟨1, _⟩ => (.write 0 (.conj (.disj (.read 0) (.read 0)) (.read 0)) 3)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.atomicTestWrite (.disj (.neg (.read 0)) (.disj (.read 0) (.read 0))) 0 (.read 0) 1 4)
  | ⟨4, _⟩ => (.write 0 (.read 0) 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w60l : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.neg (.read 0)) (.conj (.read 0) (.read 0))) 1 1)
  | ⟨1, _⟩ => (.write 0 (.conj (.disj (.read 0) (.read 0)) (.read 0)) 3)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.branch (.disj (.neg (.read 0)) (.disj (.read 0) (.read 0))) 4 4)
  | ⟨4, _⟩ => (.write 0 (.read 0) 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w60l : LocalSimulation new_w60l old_w60l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w60l old_w60l ⟨0, by decide⟩ from learned_3_general _ _ 0 (.disj (.neg (.read 0)) (.conj (.read 0) (.read 0))) 0 (.conj (.disj (.read 0) (.read 0)) (.read 0)) 3 1 1 rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w60l old_w60l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.conj (.disj (.read 0) (.read 0)) (.read 0)) 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w60l old_w60l ⟨2, by decide⟩ from learned_2_general _ _ 2 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w60l old_w60l ⟨3, by decide⟩ from learned_3_general _ _ 3 (.disj (.neg (.read 0)) (.disj (.read 0) (.read 0))) 0 (.read 0) 1 4 4 rfl rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w60l old_w60l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.read 0) 1 rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w60l {r : Nat} (right : Program 1 r) (roots : List (Config 1 5 r)) (el er : Bool)
    {s : Config 1 5 r} (h : Reach (⟨new_w60l, right, roots, el, er⟩ : Network 1 5 r) s) :
    Reach (⟨old_w60l, right, roots, el, er⟩ : Network 1 5 r) s :=
  reach_refinement ⟨new_w60l, right, roots, el, er⟩ ⟨old_w60l, right, roots, el, er⟩ sim_w60l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w64 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.constant true) 3)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 0) 1 (.read 1) 4 3)
  | ⟨2, _⟩ => (.atomicTestWrite (.disj (.neg (.read 1)) (.neg (.read 1))) 0 (.constant true) 3 0)
  | ⟨3, _⟩ => (.write 1 (.neg (.conj (.read 1) (.read 0))) 4)
  | ⟨4, _⟩ => (.write 1 (.read 1) 4)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w64 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.constant true) 3)
  | ⟨1, _⟩ => (.branch (.read 0) 4 3)
  | ⟨2, _⟩ => (.branch (.disj (.neg (.read 1)) (.neg (.read 1))) 0 0)
  | ⟨3, _⟩ => (.write 1 (.neg (.conj (.read 1) (.read 0))) 4)
  | ⟨4, _⟩ => (.write 1 (.read 1) 4)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w64 : LocalSimulation new_w64 old_w64 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w64 old_w64 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w64 old_w64 ⟨1, by decide⟩ from pc_fuse _ _ _ 4 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w64 old_w64 ⟨2, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w64 old_w64 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w64 old_w64 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w64 {r : Nat} (right : Program 2 r) (roots : List (Config 2 5 r)) (el er : Bool)
    {s : Config 2 5 r} (h : Reach (⟨new_w64, right, roots, el, er⟩ : Network 2 5 r) s) :
    Reach (⟨old_w64, right, roots, el, er⟩ : Network 2 5 r) s :=
  reach_refinement ⟨new_w64, right, roots, el, er⟩ ⟨old_w64, right, roots, el, er⟩ sim_w64
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w64l : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.constant true) 3)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 0) 1 (.read 1) 4 3)
  | ⟨2, _⟩ => (.atomicTestWrite (.disj (.neg (.read 1)) (.neg (.read 1))) 0 (.constant true) 3 0)
  | ⟨3, _⟩ => (.write 1 (.neg (.conj (.read 1) (.read 0))) 4)
  | ⟨4, _⟩ => (.write 1 (.read 1) 4)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w64l : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.constant true) 3)
  | ⟨1, _⟩ => (.branch (.read 0) 4 3)
  | ⟨2, _⟩ => (.branch (.disj (.neg (.read 1)) (.neg (.read 1))) 0 0)
  | ⟨3, _⟩ => (.write 1 (.neg (.conj (.read 1) (.read 0))) 4)
  | ⟨4, _⟩ => (.write 1 (.read 1) 4)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w64l : LocalSimulation new_w64l old_w64l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w64l old_w64l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.constant true) 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w64l old_w64l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.read 0) 1 (.read 1) 4 3 4 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w64l old_w64l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.disj (.neg (.read 1)) (.neg (.read 1))) 0 (.constant true) 3 0 0 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w64l old_w64l ⟨3, by decide⟩ from learned_0_general _ _ 3 1 (.neg (.conj (.read 1) (.read 0))) 4 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w64l old_w64l ⟨4, by decide⟩ from learned_0_general _ _ 4 1 (.read 1) 4 rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w64l {r : Nat} (right : Program 2 r) (roots : List (Config 2 5 r)) (el er : Bool)
    {s : Config 2 5 r} (h : Reach (⟨new_w64l, right, roots, el, er⟩ : Network 2 5 r) s) :
    Reach (⟨old_w64l, right, roots, el, er⟩ : Network 2 5 r) s :=
  reach_refinement ⟨new_w64l, right, roots, el, er⟩ ⟨old_w64l, right, roots, el, er⟩ sim_w64l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w65 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 2 1)
  | ⟨1, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨2, _⟩ => (.write 0 (.neg (.neg (.constant false))) 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w65 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 2 1)
  | ⟨1, _⟩ => (.write 0 (.read 0) 1)
  | ⟨2, _⟩ => (.write 0 (.neg (.neg (.constant false))) 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def part_w65 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 2 1)
  | ⟨1, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨2, _⟩ => (.write 0 (.neg (.neg (.constant false))) 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def netN_w65 : Network 1 3 3 := ⟨new_w65, part_w65, [⟨0, 0, 0⟩], true, true⟩
def netO_w65 : Network 1 3 3 := ⟨old_w65, part_w65, [⟨0, 0, 0⟩], true, true⟩
def reachO_w65 : List (Config 1 3 3) := [⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨1, 0, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩, ⟨2, 1, 0⟩, ⟨2, 1, 1⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w65 :
    Reach netN_w65 (⟨1, 0, 1⟩ : Config 1 3 3) ∧
      ¬ Reach netO_w65 (⟨1, 0, 1⟩ : Config 1 3 3) :=
  ⟨reach_of_trace netN_w65 [⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 1⟩] _ (by decide),
   unreach_of_check netO_w65 reachO_w65 _ (by decide)⟩

def new_w67 : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.disj (.read 0) (.constant true)) (.read 0)) 3)
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.jump 4)
  | ⟨4, _⟩ => (.branch (.read 0) 3 0)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w67 : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.disj (.read 0) (.constant true)) (.read 0)) 3)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.jump 4)
  | ⟨4, _⟩ => (.branch (.read 0) 3 0)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w67 : LocalSimulation new_w67 old_w67 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w67 old_w67 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w67 old_w67 ⟨1, by decide⟩ from pc_thread _ _ _ 3 _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w67 old_w67 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w67 old_w67 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w67 old_w67 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w67 {r : Nat} (right : Program 1 r) (roots : List (Config 1 5 r)) (el er : Bool)
    {s : Config 1 5 r} (h : Reach (⟨new_w67, right, roots, el, er⟩ : Network 1 5 r) s) :
    Reach (⟨old_w67, right, roots, el, er⟩ : Network 1 5 r) s :=
  reach_refinement ⟨new_w67, right, roots, el, er⟩ ⟨old_w67, right, roots, el, er⟩ sim_w67
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w67l : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.disj (.read 0) (.constant true)) (.read 0)) 3)
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.jump 4)
  | ⟨4, _⟩ => (.branch (.read 0) 3 0)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w67l : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.disj (.read 0) (.constant true)) (.read 0)) 3)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.jump 4)
  | ⟨4, _⟩ => (.branch (.read 0) 3 0)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w67l : LocalSimulation new_w67l old_w67l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w67l old_w67l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.conj (.disj (.read 0) (.constant true)) (.read 0)) 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w67l old_w67l ⟨1, by decide⟩ from learned_14_general _ _ 1 4 3 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w67l old_w67l ⟨2, by decide⟩ from learned_2_general _ _ 2 0 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w67l old_w67l ⟨3, by decide⟩ from learned_2_general _ _ 3 4 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w67l old_w67l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.read 0) 3 0 rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w67l {r : Nat} (right : Program 1 r) (roots : List (Config 1 5 r)) (el er : Bool)
    {s : Config 1 5 r} (h : Reach (⟨new_w67l, right, roots, el, er⟩ : Network 1 5 r) s) :
    Reach (⟨old_w67l, right, roots, el, er⟩ : Network 1 5 r) s :=
  reach_refinement ⟨new_w67l, right, roots, el, er⟩ ⟨old_w67l, right, roots, el, er⟩ sim_w67l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w69 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.neg (.neg (.read 0))) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w69 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.neg (.neg (.read 0))) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w69 : LocalSimulation new_w69 old_w69 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w69 old_w69 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w69 old_w69 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w69 old_w69 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w69 {r : Nat} (right : Program 2 r) (roots : List (Config 2 3 r)) (el er : Bool)
    {s : Config 2 3 r} (h : Reach (⟨new_w69, right, roots, el, er⟩ : Network 2 3 r) s) :
    Reach (⟨old_w69, right, roots, el, er⟩ : Network 2 3 r) s :=
  reach_refinement ⟨new_w69, right, roots, el, er⟩ ⟨old_w69, right, roots, el, er⟩ sim_w69
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w69l : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.neg (.neg (.read 0))) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w69l : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.neg (.neg (.read 0))) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w69l : LocalSimulation new_w69l old_w69l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w69l old_w69l ⟨0, by decide⟩ from learned_4_general _ _ 0 rfl)
    | ⟨1, _⟩ => (show PcSim new_w69l old_w69l ⟨1, by decide⟩ from learned_4_general _ _ 1 rfl)
    | ⟨2, _⟩ => (show PcSim new_w69l old_w69l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.neg (.neg (.read 0))) 2 rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w69l {r : Nat} (right : Program 2 r) (roots : List (Config 2 3 r)) (el er : Bool)
    {s : Config 2 3 r} (h : Reach (⟨new_w69l, right, roots, el, er⟩ : Network 2 3 r) s) :
    Reach (⟨old_w69l, right, roots, el, er⟩ : Network 2 3 r) s :=
  reach_refinement ⟨new_w69l, right, roots, el, er⟩ ⟨old_w69l, right, roots, el, er⟩ sim_w69l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w70 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 2)
  | ⟨1, _⟩ => (.write 1 (.read 2) 3)
  | ⟨2, _⟩ => (.write 0 (.neg (.read 2)) 1)
  | ⟨3, _⟩ => (.jump 3)
  | ⟨4, _⟩ => (.write 0 (.read 1) 4)
  | ⟨5, _⟩ => (.jump 5)
  | ⟨6, _⟩ => (.write 0 (.read 2) 3)
  | ⟨7, _⟩ => (.branch (.read 2) 3 1)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w70 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 2)
  | ⟨1, _⟩ => (.write 1 (.read 2) 3)
  | ⟨2, _⟩ => (.write 0 (.neg (.read 2)) 1)
  | ⟨3, _⟩ => (.jump 3)
  | ⟨4, _⟩ => (.write 0 (.read 1) 4)
  | ⟨5, _⟩ => (.jump 5)
  | ⟨6, _⟩ => (.write 0 (.read 2) 3)
  | ⟨7, _⟩ => (.branch (.read 2) 3 1)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w70 : LocalSimulation new_w70 old_w70 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w70 old_w70 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w70 old_w70 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w70 old_w70 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w70 old_w70 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w70 old_w70 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w70 old_w70 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w70 old_w70 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w70 old_w70 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w70 {r : Nat} (right : Program 3 r) (roots : List (Config 3 8 r)) (el er : Bool)
    {s : Config 3 8 r} (h : Reach (⟨new_w70, right, roots, el, er⟩ : Network 3 8 r) s) :
    Reach (⟨old_w70, right, roots, el, er⟩ : Network 3 8 r) s :=
  reach_refinement ⟨new_w70, right, roots, el, er⟩ ⟨old_w70, right, roots, el, er⟩ sim_w70
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w70l : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 2)
  | ⟨1, _⟩ => (.write 1 (.read 2) 3)
  | ⟨2, _⟩ => (.write 0 (.neg (.read 2)) 1)
  | ⟨3, _⟩ => (.jump 3)
  | ⟨4, _⟩ => (.write 0 (.read 1) 4)
  | ⟨5, _⟩ => (.jump 5)
  | ⟨6, _⟩ => (.write 0 (.read 2) 3)
  | ⟨7, _⟩ => (.branch (.read 2) 3 1)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w70l : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 2)
  | ⟨1, _⟩ => (.write 1 (.read 2) 3)
  | ⟨2, _⟩ => (.write 0 (.neg (.read 2)) 1)
  | ⟨3, _⟩ => (.jump 3)
  | ⟨4, _⟩ => (.write 0 (.read 1) 4)
  | ⟨5, _⟩ => (.jump 5)
  | ⟨6, _⟩ => (.write 0 (.read 2) 3)
  | ⟨7, _⟩ => (.branch (.read 2) 3 1)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w70l : LocalSimulation new_w70l old_w70l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w70l old_w70l ⟨0, by decide⟩ from learned_2_general _ _ 0 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w70l old_w70l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.read 2) 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w70l old_w70l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.neg (.read 2)) 1 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w70l old_w70l ⟨3, by decide⟩ from learned_2_general _ _ 3 3 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w70l old_w70l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.read 1) 4 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w70l old_w70l ⟨5, by decide⟩ from learned_2_general _ _ 5 5 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w70l old_w70l ⟨6, by decide⟩ from learned_0_general _ _ 6 0 (.read 2) 3 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w70l old_w70l ⟨7, by decide⟩ from learned_1_general _ _ 7 (.read 2) 3 1 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w70l {r : Nat} (right : Program 3 r) (roots : List (Config 3 8 r)) (el er : Bool)
    {s : Config 3 8 r} (h : Reach (⟨new_w70l, right, roots, el, er⟩ : Network 3 8 r) s) :
    Reach (⟨old_w70l, right, roots, el, er⟩ : Network 3 8 r) s :=
  reach_refinement ⟨new_w70l, right, roots, el, er⟩ ⟨old_w70l, right, roots, el, er⟩ sim_w70l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w73 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 0) 3)
  | ⟨1, _⟩ => (.write 1 (.neg (.read 0)) 1)
  | ⟨2, _⟩ => (.branch (.read 1) 1 2)
  | ⟨3, _⟩ => (.write 0 (.disj (.neg (.read 0)) (.conj (.read 0) (.read 1))) 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w73 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 0) 3)
  | ⟨1, _⟩ => (.write 1 (.read 0) 1)
  | ⟨2, _⟩ => (.branch (.read 1) 1 2)
  | ⟨3, _⟩ => (.write 0 (.disj (.neg (.read 0)) (.conj (.read 0) (.read 1))) 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def part_w73 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 0) 3)
  | ⟨1, _⟩ => (.write 1 (.read 0) 1)
  | ⟨2, _⟩ => (.branch (.read 1) 1 2)
  | ⟨3, _⟩ => (.write 0 (.disj (.neg (.read 0)) (.conj (.read 0) (.read 1))) 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def netN_w73 : Network 2 4 4 := ⟨new_w73, part_w73, [⟨0, 0, 0⟩], true, true⟩
def netO_w73 : Network 2 4 4 := ⟨old_w73, part_w73, [⟨0, 0, 0⟩], true, true⟩
def reachO_w73 : List (Config 2 4 4) := [⟨0, 0, 0⟩, ⟨0, 1, 1⟩, ⟨0, 1, 3⟩, ⟨0, 3, 0⟩, ⟨1, 0, 1⟩, ⟨1, 0, 3⟩, ⟨1, 1, 0⟩, ⟨1, 1, 3⟩, ⟨1, 3, 1⟩, ⟨1, 3, 3⟩, ⟨3, 0, 0⟩, ⟨3, 1, 1⟩, ⟨3, 1, 3⟩, ⟨3, 3, 0⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w73 :
    Reach netN_w73 (⟨1, 1, 1⟩ : Config 2 4 4) ∧
      ¬ Reach netO_w73 (⟨1, 1, 1⟩ : Config 2 4 4) :=
  ⟨reach_of_trace netN_w73 [⟨0, 0, 0⟩, ⟨3, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 3, 3⟩, ⟨1, 1, 3⟩, ⟨1, 1, 1⟩] _ (by decide),
   unreach_of_check netO_w73 reachO_w73 _ (by decide)⟩

def new_w75 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.write 0 (.read 0) 0)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 0 (.constant true) 1)
  | ⟨4, _⟩ => (.branch (.neg (.conj (.read 0) (.read 0))) 5 4)
  | ⟨5, _⟩ => (.jump 2)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w75 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.write 0 (.read 0) 0)
  | ⟨2, _⟩ => (.jump 5)
  | ⟨3, _⟩ => (.write 0 (.constant true) 1)
  | ⟨4, _⟩ => (.branch (.neg (.conj (.read 0) (.read 0))) 5 4)
  | ⟨5, _⟩ => (.jump 2)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w75 : LocalSimulation new_w75 old_w75 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w75 old_w75 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w75 old_w75 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w75 old_w75 ⟨2, by decide⟩ from pc_thread _ _ _ 5 _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w75 old_w75 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w75 old_w75 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w75 old_w75 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w75 {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w75, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w75, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w75, right, roots, el, er⟩ ⟨old_w75, right, roots, el, er⟩ sim_w75
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w75l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.write 0 (.read 0) 0)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 0 (.constant true) 1)
  | ⟨4, _⟩ => (.branch (.neg (.conj (.read 0) (.read 0))) 5 4)
  | ⟨5, _⟩ => (.jump 2)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w75l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.write 0 (.read 0) 0)
  | ⟨2, _⟩ => (.jump 5)
  | ⟨3, _⟩ => (.write 0 (.constant true) 1)
  | ⟨4, _⟩ => (.branch (.neg (.conj (.read 0) (.read 0))) 5 4)
  | ⟨5, _⟩ => (.jump 2)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w75l : LocalSimulation new_w75l old_w75l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w75l old_w75l ⟨0, by decide⟩ from learned_2_general _ _ 0 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w75l old_w75l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.read 0) 0 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w75l old_w75l ⟨2, by decide⟩ from learned_5_general _ _ 2 rfl)
    | ⟨3, _⟩ => (show PcSim new_w75l old_w75l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.constant true) 1 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w75l old_w75l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.neg (.conj (.read 0) (.read 0))) 5 4 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w75l old_w75l ⟨5, by decide⟩ from learned_2_general _ _ 5 2 rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w75l {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w75l, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w75l, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w75l, right, roots, el, er⟩ ⟨old_w75l, right, roots, el, er⟩ sim_w75l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w77 : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 0)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.jump 1)
  | ⟨3, _⟩ => (.write 0 (.neg (.conj (.read 0) (.read 0))) 2)
  | ⟨4, _⟩ => (.write 0 (.disj (.disj (.read 0) (.constant true)) (.conj (.read 0) (.read 0))) 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w77 : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 0)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.jump 1)
  | ⟨3, _⟩ => (.write 0 (.neg (.conj (.read 0) (.read 0))) 2)
  | ⟨4, _⟩ => (.write 0 (.disj (.disj (.read 0) (.constant true)) (.conj (.read 0) (.read 0))) 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w77 : LocalSimulation new_w77 old_w77 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w77 old_w77 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w77 old_w77 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w77 old_w77 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w77 old_w77 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w77 old_w77 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w77 {r : Nat} (right : Program 1 r) (roots : List (Config 1 5 r)) (el er : Bool)
    {s : Config 1 5 r} (h : Reach (⟨new_w77, right, roots, el, er⟩ : Network 1 5 r) s) :
    Reach (⟨old_w77, right, roots, el, er⟩ : Network 1 5 r) s :=
  reach_refinement ⟨new_w77, right, roots, el, er⟩ ⟨old_w77, right, roots, el, er⟩ sim_w77
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w77l : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 0)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.jump 1)
  | ⟨3, _⟩ => (.write 0 (.neg (.conj (.read 0) (.read 0))) 2)
  | ⟨4, _⟩ => (.write 0 (.disj (.disj (.read 0) (.constant true)) (.conj (.read 0) (.read 0))) 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w77l : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 0)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.jump 1)
  | ⟨3, _⟩ => (.write 0 (.neg (.conj (.read 0) (.read 0))) 2)
  | ⟨4, _⟩ => (.write 0 (.disj (.disj (.read 0) (.constant true)) (.conj (.read 0) (.read 0))) 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w77l : LocalSimulation new_w77l old_w77l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w77l old_w77l ⟨0, by decide⟩ from learned_2_general _ _ 0 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w77l old_w77l ⟨1, by decide⟩ from learned_2_general _ _ 1 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w77l old_w77l ⟨2, by decide⟩ from learned_2_general _ _ 2 1 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w77l old_w77l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.neg (.conj (.read 0) (.read 0))) 2 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w77l old_w77l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.disj (.disj (.read 0) (.constant true)) (.conj (.read 0) (.read 0))) 3 rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w77l {r : Nat} (right : Program 1 r) (roots : List (Config 1 5 r)) (el er : Bool)
    {s : Config 1 5 r} (h : Reach (⟨new_w77l, right, roots, el, er⟩ : Network 1 5 r) s) :
    Reach (⟨old_w77l, right, roots, el, er⟩ : Network 1 5 r) s :=
  reach_refinement ⟨new_w77l, right, roots, el, er⟩ ⟨old_w77l, right, roots, el, er⟩ sim_w77l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w80 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.read 1)) 1)
  | ⟨1, _⟩ => (.jump 0)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 1) 0 (.neg (.read 1)) 1 0)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.write 0 (.disj (.read 0) (.neg (.read 0))) 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w80 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.read 1)) 1)
  | ⟨1, _⟩ => (.jump 0)
  | ⟨2, _⟩ => (.branch (.read 1) 0 0)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.write 0 (.disj (.read 0) (.neg (.read 0))) 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w80 : LocalSimulation new_w80 old_w80 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w80 old_w80 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w80 old_w80 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w80 old_w80 ⟨2, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w80 old_w80 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w80 old_w80 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w80 {r : Nat} (right : Program 2 r) (roots : List (Config 2 5 r)) (el er : Bool)
    {s : Config 2 5 r} (h : Reach (⟨new_w80, right, roots, el, er⟩ : Network 2 5 r) s) :
    Reach (⟨old_w80, right, roots, el, er⟩ : Network 2 5 r) s :=
  reach_refinement ⟨new_w80, right, roots, el, er⟩ ⟨old_w80, right, roots, el, er⟩ sim_w80
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w80l : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.read 1)) 1)
  | ⟨1, _⟩ => (.jump 0)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 1) 0 (.neg (.read 1)) 1 0)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.write 0 (.disj (.read 0) (.neg (.read 0))) 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w80l : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.read 1)) 1)
  | ⟨1, _⟩ => (.jump 0)
  | ⟨2, _⟩ => (.branch (.read 1) 0 0)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.write 0 (.disj (.read 0) (.neg (.read 0))) 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w80l : LocalSimulation new_w80l old_w80l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w80l old_w80l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.neg (.read 1)) 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w80l old_w80l ⟨1, by decide⟩ from learned_2_general _ _ 1 0 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w80l old_w80l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.read 1) 0 (.neg (.read 1)) 1 0 0 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w80l old_w80l ⟨3, by decide⟩ from learned_4_general _ _ 3 rfl)
    | ⟨4, _⟩ => (show PcSim new_w80l old_w80l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.disj (.read 0) (.neg (.read 0))) 3 rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w80l {r : Nat} (right : Program 2 r) (roots : List (Config 2 5 r)) (el er : Bool)
    {s : Config 2 5 r} (h : Reach (⟨new_w80l, right, roots, el, er⟩ : Network 2 5 r) s) :
    Reach (⟨old_w80l, right, roots, el, er⟩ : Network 2 5 r) s :=
  reach_refinement ⟨new_w80l, right, roots, el, er⟩ ⟨old_w80l, right, roots, el, er⟩ sim_w80l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w81 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 2)
  | ⟨1, _⟩ => (.atomicTestWrite (.conj (.read 0) (.read 0)) 0 (.disj (.read 0) (.disj (.read 0) (.read 0))) 1 0)
  | ⟨2, _⟩ => (.write 0 (.disj (.read 0) (.disj (.read 0) (.read 0))) 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w81 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 2)
  | ⟨1, _⟩ => (.branch (.conj (.read 0) (.read 0)) 2 0)
  | ⟨2, _⟩ => (.write 0 (.disj (.read 0) (.disj (.read 0) (.read 0))) 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w81 : LocalSimulation new_w81 old_w81 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w81 old_w81 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w81 old_w81 ⟨1, by decide⟩ from pc_fuse _ _ _ 2 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w81 old_w81 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w81 {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w81, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w81, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w81, right, roots, el, er⟩ ⟨old_w81, right, roots, el, er⟩ sim_w81
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w81l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 2)
  | ⟨1, _⟩ => (.atomicTestWrite (.conj (.read 0) (.read 0)) 0 (.disj (.read 0) (.disj (.read 0) (.read 0))) 1 0)
  | ⟨2, _⟩ => (.write 0 (.disj (.read 0) (.disj (.read 0) (.read 0))) 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w81l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 2)
  | ⟨1, _⟩ => (.branch (.conj (.read 0) (.read 0)) 2 0)
  | ⟨2, _⟩ => (.write 0 (.disj (.read 0) (.disj (.read 0) (.read 0))) 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w81l : LocalSimulation new_w81l old_w81l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w81l old_w81l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 0) 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w81l old_w81l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.conj (.read 0) (.read 0)) 0 (.disj (.read 0) (.disj (.read 0) (.read 0))) 1 0 2 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w81l old_w81l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.disj (.read 0) (.disj (.read 0) (.read 0))) 1 rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w81l {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w81l, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w81l, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w81l, right, roots, el, er⟩ ⟨old_w81l, right, roots, el, er⟩ sim_w81l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w82 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 0)
  | ⟨1, _⟩ => (.atomicTestWrite (.disj (.neg (.read 0)) (.read 0)) 0 (.constant false) 3 3)
  | ⟨2, _⟩ => (.branch (.read 0) 5 2)
  | ⟨3, _⟩ => (.write 0 (.constant false) 3)
  | ⟨4, _⟩ => (.atomicTestWrite (.read 0) 0 (.read 0) 0 3)
  | ⟨5, _⟩ => (.write 0 (.disj (.read 0) (.disj (.read 0) (.constant false))) 5)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w82 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 0)
  | ⟨1, _⟩ => (.branch (.disj (.neg (.read 0)) (.read 0)) 3 3)
  | ⟨2, _⟩ => (.branch (.read 0) 5 2)
  | ⟨3, _⟩ => (.write 0 (.constant false) 3)
  | ⟨4, _⟩ => (.branch (.read 0) 0 3)
  | ⟨5, _⟩ => (.write 0 (.disj (.read 0) (.disj (.read 0) (.constant false))) 5)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w82 : LocalSimulation new_w82 old_w82 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w82 old_w82 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w82 old_w82 ⟨1, by decide⟩ from pc_fuse _ _ _ 3 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w82 old_w82 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w82 old_w82 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w82 old_w82 ⟨4, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w82 old_w82 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w82 {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w82, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w82, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w82, right, roots, el, er⟩ ⟨old_w82, right, roots, el, er⟩ sim_w82
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w82l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 0)
  | ⟨1, _⟩ => (.atomicTestWrite (.disj (.neg (.read 0)) (.read 0)) 0 (.constant false) 3 3)
  | ⟨2, _⟩ => (.branch (.read 0) 5 2)
  | ⟨3, _⟩ => (.write 0 (.constant false) 3)
  | ⟨4, _⟩ => (.atomicTestWrite (.read 0) 0 (.read 0) 0 3)
  | ⟨5, _⟩ => (.write 0 (.disj (.read 0) (.disj (.read 0) (.constant false))) 5)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w82l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 0)
  | ⟨1, _⟩ => (.branch (.disj (.neg (.read 0)) (.read 0)) 3 3)
  | ⟨2, _⟩ => (.branch (.read 0) 5 2)
  | ⟨3, _⟩ => (.write 0 (.constant false) 3)
  | ⟨4, _⟩ => (.branch (.read 0) 0 3)
  | ⟨5, _⟩ => (.write 0 (.disj (.read 0) (.disj (.read 0) (.constant false))) 5)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w82l : LocalSimulation new_w82l old_w82l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w82l old_w82l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 0) 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w82l old_w82l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.disj (.neg (.read 0)) (.read 0)) 0 (.constant false) 3 3 3 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w82l old_w82l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.read 0) 5 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w82l old_w82l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.constant false) 3 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w82l old_w82l ⟨4, by decide⟩ from learned_3_general _ _ 4 (.read 0) 0 (.read 0) 0 3 0 rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w82l old_w82l ⟨5, by decide⟩ from learned_0_general _ _ 5 0 (.disj (.read 0) (.disj (.read 0) (.constant false))) 5 rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w82l {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w82l, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w82l, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w82l, right, roots, el, er⟩ ⟨old_w82l, right, roots, el, er⟩ sim_w82l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w85 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 2)
  | ⟨1, _⟩ => (.branch (.constant true) 2 0)
  | ⟨2, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w85 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 2)
  | ⟨1, _⟩ => (.branch (.constant true) 2 0)
  | ⟨2, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w85 : LocalSimulation new_w85 old_w85 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w85 old_w85 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w85 old_w85 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w85 old_w85 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w85 {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w85, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w85, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w85, right, roots, el, er⟩ ⟨old_w85, right, roots, el, er⟩ sim_w85
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w85l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 2)
  | ⟨1, _⟩ => (.branch (.constant true) 2 0)
  | ⟨2, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w85l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 2)
  | ⟨1, _⟩ => (.branch (.constant true) 2 0)
  | ⟨2, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w85l : LocalSimulation new_w85l old_w85l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w85l old_w85l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 0) 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w85l old_w85l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.constant true) 2 0 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w85l old_w85l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.neg (.read 0)) 1 rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w85l {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w85l, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w85l, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w85l, right, roots, el, er⟩ ⟨old_w85l, right, roots, el, er⟩ sim_w85l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w90 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.read 0) 2 (.read 2) 2 1)
  | ⟨1, _⟩ => (.write 2 (.read 2) 2)
  | ⟨2, _⟩ => (.branch (.disj (.neg (.read 1)) (.read 1)) 1 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w90 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 1 1)
  | ⟨1, _⟩ => (.write 2 (.read 2) 2)
  | ⟨2, _⟩ => (.branch (.disj (.neg (.read 1)) (.read 1)) 1 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w90 : LocalSimulation new_w90 old_w90 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w90 old_w90 ⟨0, by decide⟩ from pc_fuse _ _ _ 1 _ _ _ _ _ rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w90 old_w90 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w90 old_w90 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w90 {r : Nat} (right : Program 3 r) (roots : List (Config 3 3 r)) (el er : Bool)
    {s : Config 3 3 r} (h : Reach (⟨new_w90, right, roots, el, er⟩ : Network 3 3 r) s) :
    Reach (⟨old_w90, right, roots, el, er⟩ : Network 3 3 r) s :=
  reach_refinement ⟨new_w90, right, roots, el, er⟩ ⟨old_w90, right, roots, el, er⟩ sim_w90
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w90l : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.read 0) 2 (.read 2) 2 1)
  | ⟨1, _⟩ => (.write 2 (.read 2) 2)
  | ⟨2, _⟩ => (.branch (.disj (.neg (.read 1)) (.read 1)) 1 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w90l : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 1 1)
  | ⟨1, _⟩ => (.write 2 (.read 2) 2)
  | ⟨2, _⟩ => (.branch (.disj (.neg (.read 1)) (.read 1)) 1 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w90l : LocalSimulation new_w90l old_w90l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w90l old_w90l ⟨0, by decide⟩ from learned_3_general _ _ 0 (.read 0) 2 (.read 2) 2 1 1 rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w90l old_w90l ⟨1, by decide⟩ from learned_0_general _ _ 1 2 (.read 2) 2 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w90l old_w90l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.disj (.neg (.read 1)) (.read 1)) 1 1 rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w90l {r : Nat} (right : Program 3 r) (roots : List (Config 3 3 r)) (el er : Bool)
    {s : Config 3 3 r} (h : Reach (⟨new_w90l, right, roots, el, er⟩ : Network 3 3 r) s) :
    Reach (⟨old_w90l, right, roots, el, er⟩ : Network 3 3 r) s :=
  reach_refinement ⟨new_w90l, right, roots, el, er⟩ ⟨old_w90l, right, roots, el, er⟩ sim_w90l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w95 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.constant false) 6)
  | ⟨1, _⟩ => (.branch (.read 1) 5 2)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.branch (.disj (.read 0) (.disj (.read 0) (.read 0))) 6 6)
  | ⟨4, _⟩ => .halt
  | ⟨5, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.disj (.neg (.read 2)) (.read 1)) 2 5)
  | ⟨6, _⟩ => (.write 0 (.disj (.neg (.read 2)) (.read 1)) 2)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w95 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.constant false) 6)
  | ⟨1, _⟩ => (.branch (.read 1) 5 2)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.branch (.disj (.read 0) (.disj (.read 0) (.read 0))) 6 6)
  | ⟨4, _⟩ => .halt
  | ⟨5, _⟩ => (.branch (.neg (.read 0)) 6 5)
  | ⟨6, _⟩ => (.write 0 (.disj (.neg (.read 2)) (.read 1)) 2)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w95 : LocalSimulation new_w95 old_w95 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w95 old_w95 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w95 old_w95 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w95 old_w95 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w95 old_w95 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w95 old_w95 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w95 old_w95 ⟨5, by decide⟩ from pc_fuse _ _ _ 6 _ _ _ _ _ rfl rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w95 old_w95 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w95 {r : Nat} (right : Program 3 r) (roots : List (Config 3 7 r)) (el er : Bool)
    {s : Config 3 7 r} (h : Reach (⟨new_w95, right, roots, el, er⟩ : Network 3 7 r) s) :
    Reach (⟨old_w95, right, roots, el, er⟩ : Network 3 7 r) s :=
  reach_refinement ⟨new_w95, right, roots, el, er⟩ ⟨old_w95, right, roots, el, er⟩ sim_w95
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w95l : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.constant false) 6)
  | ⟨1, _⟩ => (.branch (.read 1) 5 2)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.branch (.disj (.read 0) (.disj (.read 0) (.read 0))) 6 6)
  | ⟨4, _⟩ => .halt
  | ⟨5, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.disj (.neg (.read 2)) (.read 1)) 2 5)
  | ⟨6, _⟩ => (.write 0 (.disj (.neg (.read 2)) (.read 1)) 2)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w95l : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.constant false) 6)
  | ⟨1, _⟩ => (.branch (.read 1) 5 2)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.branch (.disj (.read 0) (.disj (.read 0) (.read 0))) 6 6)
  | ⟨4, _⟩ => .halt
  | ⟨5, _⟩ => (.branch (.neg (.read 0)) 6 5)
  | ⟨6, _⟩ => (.write 0 (.disj (.neg (.read 2)) (.read 1)) 2)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w95l : LocalSimulation new_w95l old_w95l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w95l old_w95l ⟨0, by decide⟩ from learned_0_general _ _ 0 2 (.constant false) 6 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w95l old_w95l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.read 1) 5 2 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w95l old_w95l ⟨2, by decide⟩ from learned_2_general _ _ 2 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w95l old_w95l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.disj (.read 0) (.disj (.read 0) (.read 0))) 6 6 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w95l old_w95l ⟨4, by decide⟩ from learned_4_general _ _ 4 rfl)
    | ⟨5, _⟩ => (show PcSim new_w95l old_w95l ⟨5, by decide⟩ from learned_3_general _ _ 5 (.neg (.read 0)) 0 (.disj (.neg (.read 2)) (.read 1)) 2 5 6 rfl rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w95l old_w95l ⟨6, by decide⟩ from learned_0_general _ _ 6 0 (.disj (.neg (.read 2)) (.read 1)) 2 rfl rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w95l {r : Nat} (right : Program 3 r) (roots : List (Config 3 7 r)) (el er : Bool)
    {s : Config 3 7 r} (h : Reach (⟨new_w95l, right, roots, el, er⟩ : Network 3 7 r) s) :
    Reach (⟨old_w95l, right, roots, el, er⟩ : Network 3 7 r) s :=
  reach_refinement ⟨new_w95l, right, roots, el, er⟩ ⟨old_w95l, right, roots, el, er⟩ sim_w95l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w98 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.read 1) 2 (.read 2) 2 6)
  | ⟨1, _⟩ => (.branch (.read 0) 2 3)
  | ⟨2, _⟩ => (.write 2 (.read 2) 2)
  | ⟨3, _⟩ => (.write 1 (.read 0) 7)
  | ⟨4, _⟩ => (.jump 5)
  | ⟨5, _⟩ => (.atomicTestWrite (.constant false) 0 (.neg (.constant false)) 2 1)
  | ⟨6, _⟩ => (.write 1 (.neg (.conj (.read 0) (.read 0))) 2)
  | ⟨7, _⟩ => (.write 0 (.neg (.constant false)) 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w98 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 2 6)
  | ⟨1, _⟩ => (.branch (.read 0) 2 3)
  | ⟨2, _⟩ => (.write 2 (.read 2) 2)
  | ⟨3, _⟩ => (.write 1 (.read 0) 7)
  | ⟨4, _⟩ => (.jump 5)
  | ⟨5, _⟩ => (.branch (.constant false) 7 1)
  | ⟨6, _⟩ => (.write 1 (.neg (.conj (.read 0) (.read 0))) 2)
  | ⟨7, _⟩ => (.write 0 (.neg (.constant false)) 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w98 : LocalSimulation new_w98 old_w98 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w98 old_w98 ⟨0, by decide⟩ from pc_fuse _ _ _ 2 _ _ _ _ _ rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w98 old_w98 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w98 old_w98 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w98 old_w98 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w98 old_w98 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w98 old_w98 ⟨5, by decide⟩ from pc_fuse _ _ _ 7 _ _ _ _ _ rfl rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w98 old_w98 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w98 old_w98 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w98 {r : Nat} (right : Program 3 r) (roots : List (Config 3 8 r)) (el er : Bool)
    {s : Config 3 8 r} (h : Reach (⟨new_w98, right, roots, el, er⟩ : Network 3 8 r) s) :
    Reach (⟨old_w98, right, roots, el, er⟩ : Network 3 8 r) s :=
  reach_refinement ⟨new_w98, right, roots, el, er⟩ ⟨old_w98, right, roots, el, er⟩ sim_w98
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w98l : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.read 1) 2 (.read 2) 2 6)
  | ⟨1, _⟩ => (.branch (.read 0) 2 3)
  | ⟨2, _⟩ => (.write 2 (.read 2) 2)
  | ⟨3, _⟩ => (.write 1 (.read 0) 7)
  | ⟨4, _⟩ => (.jump 5)
  | ⟨5, _⟩ => (.atomicTestWrite (.constant false) 0 (.neg (.constant false)) 2 1)
  | ⟨6, _⟩ => (.write 1 (.neg (.conj (.read 0) (.read 0))) 2)
  | ⟨7, _⟩ => (.write 0 (.neg (.constant false)) 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w98l : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 2 6)
  | ⟨1, _⟩ => (.branch (.read 0) 2 3)
  | ⟨2, _⟩ => (.write 2 (.read 2) 2)
  | ⟨3, _⟩ => (.write 1 (.read 0) 7)
  | ⟨4, _⟩ => (.jump 5)
  | ⟨5, _⟩ => (.branch (.constant false) 7 1)
  | ⟨6, _⟩ => (.write 1 (.neg (.conj (.read 0) (.read 0))) 2)
  | ⟨7, _⟩ => (.write 0 (.neg (.constant false)) 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w98l : LocalSimulation new_w98l old_w98l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w98l old_w98l ⟨0, by decide⟩ from learned_3_general _ _ 0 (.read 1) 2 (.read 2) 2 6 2 rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w98l old_w98l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.read 0) 2 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w98l old_w98l ⟨2, by decide⟩ from learned_0_general _ _ 2 2 (.read 2) 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w98l old_w98l ⟨3, by decide⟩ from learned_0_general _ _ 3 1 (.read 0) 7 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w98l old_w98l ⟨4, by decide⟩ from learned_2_general _ _ 4 5 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w98l old_w98l ⟨5, by decide⟩ from learned_3_general _ _ 5 (.constant false) 0 (.neg (.constant false)) 2 1 7 rfl rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w98l old_w98l ⟨6, by decide⟩ from learned_0_general _ _ 6 1 (.neg (.conj (.read 0) (.read 0))) 2 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w98l old_w98l ⟨7, by decide⟩ from learned_0_general _ _ 7 0 (.neg (.constant false)) 2 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w98l {r : Nat} (right : Program 3 r) (roots : List (Config 3 8 r)) (el er : Bool)
    {s : Config 3 8 r} (h : Reach (⟨new_w98l, right, roots, el, er⟩ : Network 3 8 r) s) :
    Reach (⟨old_w98l, right, roots, el, er⟩ : Network 3 8 r) s :=
  reach_refinement ⟨new_w98l, right, roots, el, er⟩ ⟨old_w98l, right, roots, el, er⟩ sim_w98l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w99 : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 1 3)
  | ⟨1, _⟩ => (.write 2 (.read 2) 5)
  | ⟨2, _⟩ => (.atomicTestWrite (.conj (.disj (.constant false) (.read 1)) (.read 2)) 0 (.read 2) 1 3)
  | ⟨3, _⟩ => (.write 0 (.read 1) 3)
  | ⟨4, _⟩ => (.write 0 (.read 2) 1)
  | ⟨5, _⟩ => (.jump 2)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w99 : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 1 3)
  | ⟨1, _⟩ => (.write 2 (.read 2) 5)
  | ⟨2, _⟩ => (.branch (.conj (.disj (.constant false) (.read 1)) (.read 2)) 4 3)
  | ⟨3, _⟩ => (.write 0 (.read 1) 3)
  | ⟨4, _⟩ => (.write 0 (.read 2) 1)
  | ⟨5, _⟩ => (.jump 2)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w99 : LocalSimulation new_w99 old_w99 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w99 old_w99 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w99 old_w99 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w99 old_w99 ⟨2, by decide⟩ from pc_fuse _ _ _ 4 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w99 old_w99 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w99 old_w99 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w99 old_w99 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w99 {r : Nat} (right : Program 3 r) (roots : List (Config 3 6 r)) (el er : Bool)
    {s : Config 3 6 r} (h : Reach (⟨new_w99, right, roots, el, er⟩ : Network 3 6 r) s) :
    Reach (⟨old_w99, right, roots, el, er⟩ : Network 3 6 r) s :=
  reach_refinement ⟨new_w99, right, roots, el, er⟩ ⟨old_w99, right, roots, el, er⟩ sim_w99
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w99l : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 1 3)
  | ⟨1, _⟩ => (.write 2 (.read 2) 5)
  | ⟨2, _⟩ => (.atomicTestWrite (.conj (.disj (.constant false) (.read 1)) (.read 2)) 0 (.read 2) 1 3)
  | ⟨3, _⟩ => (.write 0 (.read 1) 3)
  | ⟨4, _⟩ => (.write 0 (.read 2) 1)
  | ⟨5, _⟩ => (.jump 2)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w99l : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 1 3)
  | ⟨1, _⟩ => (.write 2 (.read 2) 5)
  | ⟨2, _⟩ => (.branch (.conj (.disj (.constant false) (.read 1)) (.read 2)) 4 3)
  | ⟨3, _⟩ => (.write 0 (.read 1) 3)
  | ⟨4, _⟩ => (.write 0 (.read 2) 1)
  | ⟨5, _⟩ => (.jump 2)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w99l : LocalSimulation new_w99l old_w99l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w99l old_w99l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.read 1) 1 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w99l old_w99l ⟨1, by decide⟩ from learned_0_general _ _ 1 2 (.read 2) 5 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w99l old_w99l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.conj (.disj (.constant false) (.read 1)) (.read 2)) 0 (.read 2) 1 3 4 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w99l old_w99l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.read 1) 3 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w99l old_w99l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.read 2) 1 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w99l old_w99l ⟨5, by decide⟩ from learned_2_general _ _ 5 2 rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w99l {r : Nat} (right : Program 3 r) (roots : List (Config 3 6 r)) (el er : Bool)
    {s : Config 3 6 r} (h : Reach (⟨new_w99l, right, roots, el, er⟩ : Network 3 6 r) s) :
    Reach (⟨old_w99l, right, roots, el, er⟩ : Network 3 6 r) s :=
  reach_refinement ⟨new_w99l, right, roots, el, er⟩ ⟨old_w99l, right, roots, el, er⟩ sim_w99l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w100 : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 0)
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 0) 0 (.read 0) 0 5)
  | ⟨3, _⟩ => (.atomicTestWrite (.conj (.neg (.read 0)) (.conj (.constant false) (.read 0))) 0 (.conj (.conj (.constant false) (.read 0)) (.neg (.constant true))) 2 5)
  | ⟨4, _⟩ => (.atomicTestWrite (.read 0) 0 (.conj (.conj (.constant false) (.read 0)) (.neg (.constant true))) 2 3)
  | ⟨5, _⟩ => (.branch (.read 0) 3 2)
  | ⟨6, _⟩ => (.write 0 (.conj (.conj (.constant false) (.read 0)) (.neg (.constant true))) 2)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w100 : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 0)
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => (.branch (.read 0) 0 5)
  | ⟨3, _⟩ => (.branch (.conj (.neg (.read 0)) (.conj (.constant false) (.read 0))) 6 5)
  | ⟨4, _⟩ => (.branch (.read 0) 6 3)
  | ⟨5, _⟩ => (.branch (.read 0) 3 2)
  | ⟨6, _⟩ => (.write 0 (.conj (.conj (.constant false) (.read 0)) (.neg (.constant true))) 2)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w100 : LocalSimulation new_w100 old_w100 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w100 old_w100 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w100 old_w100 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w100 old_w100 ⟨2, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w100 old_w100 ⟨3, by decide⟩ from pc_fuse _ _ _ 6 _ _ _ _ _ rfl rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w100 old_w100 ⟨4, by decide⟩ from pc_fuse _ _ _ 6 _ _ _ _ _ rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w100 old_w100 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w100 old_w100 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w100 {r : Nat} (right : Program 1 r) (roots : List (Config 1 7 r)) (el er : Bool)
    {s : Config 1 7 r} (h : Reach (⟨new_w100, right, roots, el, er⟩ : Network 1 7 r) s) :
    Reach (⟨old_w100, right, roots, el, er⟩ : Network 1 7 r) s :=
  reach_refinement ⟨new_w100, right, roots, el, er⟩ ⟨old_w100, right, roots, el, er⟩ sim_w100
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w100l : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 0)
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 0) 0 (.read 0) 0 5)
  | ⟨3, _⟩ => (.atomicTestWrite (.conj (.neg (.read 0)) (.conj (.constant false) (.read 0))) 0 (.conj (.conj (.constant false) (.read 0)) (.neg (.constant true))) 2 5)
  | ⟨4, _⟩ => (.atomicTestWrite (.read 0) 0 (.conj (.conj (.constant false) (.read 0)) (.neg (.constant true))) 2 3)
  | ⟨5, _⟩ => (.branch (.read 0) 3 2)
  | ⟨6, _⟩ => (.write 0 (.conj (.conj (.constant false) (.read 0)) (.neg (.constant true))) 2)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w100l : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 0)
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => (.branch (.read 0) 0 5)
  | ⟨3, _⟩ => (.branch (.conj (.neg (.read 0)) (.conj (.constant false) (.read 0))) 6 5)
  | ⟨4, _⟩ => (.branch (.read 0) 6 3)
  | ⟨5, _⟩ => (.branch (.read 0) 3 2)
  | ⟨6, _⟩ => (.write 0 (.conj (.conj (.constant false) (.read 0)) (.neg (.constant true))) 2)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w100l : LocalSimulation new_w100l old_w100l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w100l old_w100l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 0) 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w100l old_w100l ⟨1, by decide⟩ from learned_2_general _ _ 1 4 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w100l old_w100l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.read 0) 0 (.read 0) 0 5 0 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w100l old_w100l ⟨3, by decide⟩ from learned_3_general _ _ 3 (.conj (.neg (.read 0)) (.conj (.constant false) (.read 0))) 0 (.conj (.conj (.constant false) (.read 0)) (.neg (.constant true))) 2 5 6 rfl rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w100l old_w100l ⟨4, by decide⟩ from learned_3_general _ _ 4 (.read 0) 0 (.conj (.conj (.constant false) (.read 0)) (.neg (.constant true))) 2 3 6 rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w100l old_w100l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.read 0) 3 2 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w100l old_w100l ⟨6, by decide⟩ from learned_0_general _ _ 6 0 (.conj (.conj (.constant false) (.read 0)) (.neg (.constant true))) 2 rfl rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w100l {r : Nat} (right : Program 1 r) (roots : List (Config 1 7 r)) (el er : Bool)
    {s : Config 1 7 r} (h : Reach (⟨new_w100l, right, roots, el, er⟩ : Network 1 7 r) s) :
    Reach (⟨old_w100l, right, roots, el, er⟩ : Network 1 7 r) s :=
  reach_refinement ⟨new_w100l, right, roots, el, er⟩ ⟨old_w100l, right, roots, el, er⟩ sim_w100l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w102 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.conj (.read 0) (.neg (.read 1))) 1)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 1) 1 (.conj (.read 0) (.neg (.read 1))) 1 2)
  | ⟨2, _⟩ => (.branch (.neg (.conj (.read 1) (.read 1))) 1 3)
  | ⟨3, _⟩ => (.write 1 (.conj (.neg (.constant true)) (.read 0)) 2)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w102 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.conj (.read 0) (.neg (.read 1))) 1)
  | ⟨1, _⟩ => (.branch (.read 1) 0 2)
  | ⟨2, _⟩ => (.branch (.neg (.conj (.read 1) (.read 1))) 1 3)
  | ⟨3, _⟩ => (.write 1 (.conj (.neg (.constant true)) (.read 0)) 2)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w102 : LocalSimulation new_w102 old_w102 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w102 old_w102 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w102 old_w102 ⟨1, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w102 old_w102 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w102 old_w102 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w102 {r : Nat} (right : Program 2 r) (roots : List (Config 2 4 r)) (el er : Bool)
    {s : Config 2 4 r} (h : Reach (⟨new_w102, right, roots, el, er⟩ : Network 2 4 r) s) :
    Reach (⟨old_w102, right, roots, el, er⟩ : Network 2 4 r) s :=
  reach_refinement ⟨new_w102, right, roots, el, er⟩ ⟨old_w102, right, roots, el, er⟩ sim_w102
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w102l : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.conj (.read 0) (.neg (.read 1))) 1)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 1) 1 (.conj (.read 0) (.neg (.read 1))) 1 2)
  | ⟨2, _⟩ => (.branch (.neg (.conj (.read 1) (.read 1))) 1 3)
  | ⟨3, _⟩ => (.write 1 (.conj (.neg (.constant true)) (.read 0)) 2)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w102l : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.conj (.read 0) (.neg (.read 1))) 1)
  | ⟨1, _⟩ => (.branch (.read 1) 0 2)
  | ⟨2, _⟩ => (.branch (.neg (.conj (.read 1) (.read 1))) 1 3)
  | ⟨3, _⟩ => (.write 1 (.conj (.neg (.constant true)) (.read 0)) 2)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w102l : LocalSimulation new_w102l old_w102l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w102l old_w102l ⟨0, by decide⟩ from learned_0_general _ _ 0 1 (.conj (.read 0) (.neg (.read 1))) 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w102l old_w102l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.read 1) 1 (.conj (.read 0) (.neg (.read 1))) 1 2 0 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w102l old_w102l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.neg (.conj (.read 1) (.read 1))) 1 3 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w102l old_w102l ⟨3, by decide⟩ from learned_0_general _ _ 3 1 (.conj (.neg (.constant true)) (.read 0)) 2 rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w102l {r : Nat} (right : Program 2 r) (roots : List (Config 2 4 r)) (el er : Bool)
    {s : Config 2 4 r} (h : Reach (⟨new_w102l, right, roots, el, er⟩ : Network 2 4 r) s) :
    Reach (⟨old_w102l, right, roots, el, er⟩ : Network 2 4 r) s :=
  reach_refinement ⟨new_w102l, right, roots, el, er⟩ ⟨old_w102l, right, roots, el, er⟩ sim_w102l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w103 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.write 1 (.read 0) 0)
  | ⟨2, _⟩ => (.atomicTestWrite (.constant false) 1 (.read 0) 0 0)
  | ⟨3, _⟩ => (.branch (.disj (.conj (.read 1) (.read 0)) (.disj (.read 0) (.read 0))) 2 0)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w103 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.write 1 (.read 0) 0)
  | ⟨2, _⟩ => (.branch (.constant false) 1 0)
  | ⟨3, _⟩ => (.branch (.disj (.conj (.read 1) (.read 0)) (.disj (.read 0) (.read 0))) 2 0)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w103 : LocalSimulation new_w103 old_w103 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w103 old_w103 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w103 old_w103 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w103 old_w103 ⟨2, by decide⟩ from pc_fuse _ _ _ 1 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w103 old_w103 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w103 {r : Nat} (right : Program 2 r) (roots : List (Config 2 4 r)) (el er : Bool)
    {s : Config 2 4 r} (h : Reach (⟨new_w103, right, roots, el, er⟩ : Network 2 4 r) s) :
    Reach (⟨old_w103, right, roots, el, er⟩ : Network 2 4 r) s :=
  reach_refinement ⟨new_w103, right, roots, el, er⟩ ⟨old_w103, right, roots, el, er⟩ sim_w103
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w103l : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.write 1 (.read 0) 0)
  | ⟨2, _⟩ => (.atomicTestWrite (.constant false) 1 (.read 0) 0 0)
  | ⟨3, _⟩ => (.branch (.disj (.conj (.read 1) (.read 0)) (.disj (.read 0) (.read 0))) 2 0)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w103l : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.write 1 (.read 0) 0)
  | ⟨2, _⟩ => (.branch (.constant false) 1 0)
  | ⟨3, _⟩ => (.branch (.disj (.conj (.read 1) (.read 0)) (.disj (.read 0) (.read 0))) 2 0)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w103l : LocalSimulation new_w103l old_w103l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w103l old_w103l ⟨0, by decide⟩ from learned_2_general _ _ 0 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w103l old_w103l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.read 0) 0 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w103l old_w103l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.constant false) 1 (.read 0) 0 0 1 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w103l old_w103l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.disj (.conj (.read 1) (.read 0)) (.disj (.read 0) (.read 0))) 2 0 rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w103l {r : Nat} (right : Program 2 r) (roots : List (Config 2 4 r)) (el er : Bool)
    {s : Config 2 4 r} (h : Reach (⟨new_w103l, right, roots, el, er⟩ : Network 2 4 r) s) :
    Reach (⟨old_w103l, right, roots, el, er⟩ : Network 2 4 r) s :=
  reach_refinement ⟨new_w103l, right, roots, el, er⟩ ⟨old_w103l, right, roots, el, er⟩ sim_w103l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w104 : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 4)
  | ⟨1, _⟩ => (.branch (.read 1) 4 2)
  | ⟨2, _⟩ => (.atomicTestWrite (.neg (.read 2)) 0 (.read 0) 3 5)
  | ⟨3, _⟩ => (.jump 0)
  | ⟨4, _⟩ => (.branch (.disj (.disj (.constant false) (.read 0)) (.disj (.read 2) (.read 2))) 5 1)
  | ⟨5, _⟩ => (.write 0 (.read 0) 3)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w104 : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 4)
  | ⟨1, _⟩ => (.branch (.read 1) 4 2)
  | ⟨2, _⟩ => (.branch (.neg (.read 2)) 5 5)
  | ⟨3, _⟩ => (.jump 0)
  | ⟨4, _⟩ => (.branch (.disj (.disj (.constant false) (.read 0)) (.disj (.read 2) (.read 2))) 5 1)
  | ⟨5, _⟩ => (.write 0 (.read 0) 3)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w104 : LocalSimulation new_w104 old_w104 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w104 old_w104 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w104 old_w104 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w104 old_w104 ⟨2, by decide⟩ from pc_fuse _ _ _ 5 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w104 old_w104 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w104 old_w104 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w104 old_w104 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w104 {r : Nat} (right : Program 3 r) (roots : List (Config 3 6 r)) (el er : Bool)
    {s : Config 3 6 r} (h : Reach (⟨new_w104, right, roots, el, er⟩ : Network 3 6 r) s) :
    Reach (⟨old_w104, right, roots, el, er⟩ : Network 3 6 r) s :=
  reach_refinement ⟨new_w104, right, roots, el, er⟩ ⟨old_w104, right, roots, el, er⟩ sim_w104
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w104l : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 4)
  | ⟨1, _⟩ => (.branch (.read 1) 4 2)
  | ⟨2, _⟩ => (.atomicTestWrite (.neg (.read 2)) 0 (.read 0) 3 5)
  | ⟨3, _⟩ => (.jump 0)
  | ⟨4, _⟩ => (.branch (.disj (.disj (.constant false) (.read 0)) (.disj (.read 2) (.read 2))) 5 1)
  | ⟨5, _⟩ => (.write 0 (.read 0) 3)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w104l : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 4)
  | ⟨1, _⟩ => (.branch (.read 1) 4 2)
  | ⟨2, _⟩ => (.branch (.neg (.read 2)) 5 5)
  | ⟨3, _⟩ => (.jump 0)
  | ⟨4, _⟩ => (.branch (.disj (.disj (.constant false) (.read 0)) (.disj (.read 2) (.read 2))) 5 1)
  | ⟨5, _⟩ => (.write 0 (.read 0) 3)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w104l : LocalSimulation new_w104l old_w104l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w104l old_w104l ⟨0, by decide⟩ from learned_2_general _ _ 0 4 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w104l old_w104l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.read 1) 4 2 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w104l old_w104l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.neg (.read 2)) 0 (.read 0) 3 5 5 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w104l old_w104l ⟨3, by decide⟩ from learned_2_general _ _ 3 0 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w104l old_w104l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.disj (.disj (.constant false) (.read 0)) (.disj (.read 2) (.read 2))) 5 1 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w104l old_w104l ⟨5, by decide⟩ from learned_0_general _ _ 5 0 (.read 0) 3 rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w104l {r : Nat} (right : Program 3 r) (roots : List (Config 3 6 r)) (el er : Bool)
    {s : Config 3 6 r} (h : Reach (⟨new_w104l, right, roots, el, er⟩ : Network 3 6 r) s) :
    Reach (⟨old_w104l, right, roots, el, er⟩ : Network 3 6 r) s :=
  reach_refinement ⟨new_w104l, right, roots, el, er⟩ ⟨old_w104l, right, roots, el, er⟩ sim_w104l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w106 : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 3 0)
  | ⟨1, _⟩ => (.jump 0)
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.disj (.read 0) (.constant false))) 2 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w106 : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 3 0)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.disj (.read 0) (.constant false))) 2 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w106 : LocalSimulation new_w106 old_w106 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w106 old_w106 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w106 old_w106 ⟨1, by decide⟩ from pc_thread _ _ _ 2 _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w106 old_w106 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w106 old_w106 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w106 {r : Nat} (right : Program 1 r) (roots : List (Config 1 4 r)) (el er : Bool)
    {s : Config 1 4 r} (h : Reach (⟨new_w106, right, roots, el, er⟩ : Network 1 4 r) s) :
    Reach (⟨old_w106, right, roots, el, er⟩ : Network 1 4 r) s :=
  reach_refinement ⟨new_w106, right, roots, el, er⟩ ⟨old_w106, right, roots, el, er⟩ sim_w106
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w106l : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 3 0)
  | ⟨1, _⟩ => (.jump 0)
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.disj (.read 0) (.constant false))) 2 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w106l : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 3 0)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.disj (.read 0) (.constant false))) 2 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w106l : LocalSimulation new_w106l old_w106l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w106l old_w106l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.read 0) 3 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w106l old_w106l ⟨1, by decide⟩ from learned_14_general _ _ 1 0 2 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w106l old_w106l ⟨2, by decide⟩ from learned_2_general _ _ 2 0 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w106l old_w106l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.conj (.conj (.read 0) (.read 0)) (.disj (.read 0) (.constant false))) 2 3 rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w106l {r : Nat} (right : Program 1 r) (roots : List (Config 1 4 r)) (el er : Bool)
    {s : Config 1 4 r} (h : Reach (⟨new_w106l, right, roots, el, er⟩ : Network 1 4 r) s) :
    Reach (⟨old_w106l, right, roots, el, er⟩ : Network 1 4 r) s :=
  reach_refinement ⟨new_w106l, right, roots, el, er⟩ ⟨old_w106l, right, roots, el, er⟩ sim_w106l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w107 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.neg (.read 0))) 0)
  | ⟨1, _⟩ => (.branch (.read 0) 0 1)
  | ⟨2, _⟩ => (.jump 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w107 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.neg (.read 0))) 0)
  | ⟨1, _⟩ => (.branch (.read 0) 0 1)
  | ⟨2, _⟩ => (.jump 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w107 : LocalSimulation new_w107 old_w107 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w107 old_w107 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w107 old_w107 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w107 old_w107 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w107 {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w107, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w107, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w107, right, roots, el, er⟩ ⟨old_w107, right, roots, el, er⟩ sim_w107
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w107l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.neg (.read 0))) 0)
  | ⟨1, _⟩ => (.branch (.read 0) 0 1)
  | ⟨2, _⟩ => (.jump 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w107l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.neg (.read 0))) 0)
  | ⟨1, _⟩ => (.branch (.read 0) 0 1)
  | ⟨2, _⟩ => (.jump 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w107l : LocalSimulation new_w107l old_w107l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w107l old_w107l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.neg (.neg (.read 0))) 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w107l old_w107l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.read 0) 0 1 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w107l old_w107l ⟨2, by decide⟩ from learned_2_general _ _ 2 1 rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w107l {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w107l, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w107l, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w107l, right, roots, el, er⟩ ⟨old_w107l, right, roots, el, er⟩ sim_w107l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w110 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant false) 3 2)
  | ⟨1, _⟩ => (.branch (.conj (.read 0) (.read 0)) 1 4)
  | ⟨2, _⟩ => (.write 0 (.neg (.read 0)) 2)
  | ⟨3, _⟩ => (.branch (.read 0) 3 5)
  | ⟨4, _⟩ => (.jump 4)
  | ⟨5, _⟩ => (.branch (.read 0) 2 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w110 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant false) 3 2)
  | ⟨1, _⟩ => (.branch (.conj (.read 0) (.read 0)) 1 4)
  | ⟨2, _⟩ => (.write 0 (.neg (.read 0)) 2)
  | ⟨3, _⟩ => (.branch (.read 0) 3 5)
  | ⟨4, _⟩ => (.jump 3)
  | ⟨5, _⟩ => (.branch (.read 0) 2 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w110 : LocalSimulation new_w110 old_w110 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w110 old_w110 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w110 old_w110 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w110 old_w110 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w110 old_w110 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w110 old_w110 ⟨4, by decide⟩ from checkPc_sound _ _ _ 12 (by decide))
    | ⟨5, _⟩ => (show PcSim new_w110 old_w110 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w110 {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w110, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w110, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w110, right, roots, el, er⟩ ⟨old_w110, right, roots, el, er⟩ sim_w110
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w110l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant false) 3 2)
  | ⟨1, _⟩ => (.branch (.conj (.read 0) (.read 0)) 1 4)
  | ⟨2, _⟩ => (.write 0 (.neg (.read 0)) 2)
  | ⟨3, _⟩ => (.branch (.read 0) 3 5)
  | ⟨4, _⟩ => (.jump 4)
  | ⟨5, _⟩ => (.branch (.read 0) 2 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w110l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant false) 3 2)
  | ⟨1, _⟩ => (.branch (.conj (.read 0) (.read 0)) 1 4)
  | ⟨2, _⟩ => (.write 0 (.neg (.read 0)) 2)
  | ⟨3, _⟩ => (.branch (.read 0) 3 5)
  | ⟨4, _⟩ => (.jump 3)
  | ⟨5, _⟩ => (.branch (.read 0) 2 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w110l : LocalSimulation new_w110l old_w110l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w110l old_w110l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.constant false) 3 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w110l old_w110l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.conj (.read 0) (.read 0)) 1 4 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w110l old_w110l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.neg (.read 0)) 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w110l old_w110l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.read 0) 3 5 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w110l old_w110l ⟨4, by decide⟩ from learned_5_general _ _ 4 rfl)
    | ⟨5, _⟩ => (show PcSim new_w110l old_w110l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.read 0) 2 4 rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w110l {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w110l, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w110l, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w110l, right, roots, el, er⟩ ⟨old_w110l, right, roots, el, er⟩ sim_w110l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w111 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 1)
  | ⟨1, _⟩ => (.write 0 (.constant true) 3)
  | ⟨2, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.read 1)) 3 4)
  | ⟨3, _⟩ => (.write 1 (.neg (.read 0)) 0)
  | ⟨4, _⟩ => (.branch (.neg (.read 1)) 2 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w111 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 1)
  | ⟨1, _⟩ => (.write 0 (.constant true) 3)
  | ⟨2, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.read 1)) 3 4)
  | ⟨3, _⟩ => (.write 1 (.neg (.read 0)) 0)
  | ⟨4, _⟩ => (.branch (.neg (.read 1)) 2 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w111 : LocalSimulation new_w111 old_w111 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w111 old_w111 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w111 old_w111 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w111 old_w111 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w111 old_w111 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w111 old_w111 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w111 {r : Nat} (right : Program 2 r) (roots : List (Config 2 5 r)) (el er : Bool)
    {s : Config 2 5 r} (h : Reach (⟨new_w111, right, roots, el, er⟩ : Network 2 5 r) s) :
    Reach (⟨old_w111, right, roots, el, er⟩ : Network 2 5 r) s :=
  reach_refinement ⟨new_w111, right, roots, el, er⟩ ⟨old_w111, right, roots, el, er⟩ sim_w111
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w111l : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 1)
  | ⟨1, _⟩ => (.write 0 (.constant true) 3)
  | ⟨2, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.read 1)) 3 4)
  | ⟨3, _⟩ => (.write 1 (.neg (.read 0)) 0)
  | ⟨4, _⟩ => (.branch (.neg (.read 1)) 2 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w111l : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 1)
  | ⟨1, _⟩ => (.write 0 (.constant true) 3)
  | ⟨2, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.read 1)) 3 4)
  | ⟨3, _⟩ => (.write 1 (.neg (.read 0)) 0)
  | ⟨4, _⟩ => (.branch (.neg (.read 1)) 2 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w111l : LocalSimulation new_w111l old_w111l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w111l old_w111l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 1) 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w111l old_w111l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.constant true) 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w111l old_w111l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.conj (.conj (.read 0) (.read 0)) (.read 1)) 3 4 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w111l old_w111l ⟨3, by decide⟩ from learned_0_general _ _ 3 1 (.neg (.read 0)) 0 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w111l old_w111l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.neg (.read 1)) 2 2 rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w111l {r : Nat} (right : Program 2 r) (roots : List (Config 2 5 r)) (el er : Bool)
    {s : Config 2 5 r} (h : Reach (⟨new_w111l, right, roots, el, er⟩ : Network 2 5 r) s) :
    Reach (⟨old_w111l, right, roots, el, er⟩ : Network 2 5 r) s :=
  reach_refinement ⟨new_w111l, right, roots, el, er⟩ ⟨old_w111l, right, roots, el, er⟩ sim_w111l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w115 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 1) 4)
  | ⟨1, _⟩ => (.write 0 (.neg (.constant true)) 4)
  | ⟨2, _⟩ => (.write 1 (.read 0) 4)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.write 0 (.constant true) 0)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w115 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 1) 4)
  | ⟨1, _⟩ => (.write 0 (.neg (.constant true)) 4)
  | ⟨2, _⟩ => (.write 1 (.read 0) 4)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.branch (.neg (.constant true)) 0 4)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def part_w115 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 1) 4)
  | ⟨1, _⟩ => (.write 0 (.neg (.constant true)) 4)
  | ⟨2, _⟩ => (.write 1 (.read 0) 4)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.branch (.neg (.constant true)) 0 4)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def netN_w115 : Network 2 5 5 := ⟨new_w115, part_w115, [⟨0, 0, 0⟩], true, true⟩
def netO_w115 : Network 2 5 5 := ⟨old_w115, part_w115, [⟨0, 0, 0⟩], true, true⟩
def reachO_w115 : List (Config 2 5 5) := [⟨0, 0, 0⟩, ⟨0, 4, 0⟩, ⟨4, 0, 0⟩, ⟨4, 4, 0⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w115 :
    Reach netN_w115 (⟨0, 0, 1⟩ : Config 2 5 5) ∧
      ¬ Reach netO_w115 (⟨0, 0, 1⟩ : Config 2 5 5) :=
  ⟨reach_of_trace netN_w115 [⟨0, 0, 0⟩, ⟨4, 0, 0⟩, ⟨0, 0, 1⟩] _ (by decide),
   unreach_of_check netO_w115 reachO_w115 _ (by decide)⟩

def new_w116 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.neg (.read 0))) 1)
  | ⟨1, _⟩ => (.branch (.neg (.conj (.read 1) (.read 1))) 1 3)
  | ⟨2, _⟩ => (.atomicTestWrite (.conj (.conj (.read 0) (.read 1)) (.read 1)) 0 (.neg (.neg (.read 0))) 1 3)
  | ⟨3, _⟩ => (.atomicTestWrite (.read 1) 0 (.neg (.neg (.read 0))) 1 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w116 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.neg (.read 0))) 1)
  | ⟨1, _⟩ => (.branch (.neg (.conj (.read 1) (.read 1))) 1 3)
  | ⟨2, _⟩ => (.branch (.conj (.conj (.read 0) (.read 1)) (.read 1)) 0 3)
  | ⟨3, _⟩ => (.branch (.read 1) 0 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w116 : LocalSimulation new_w116 old_w116 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w116 old_w116 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w116 old_w116 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w116 old_w116 ⟨2, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w116 old_w116 ⟨3, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w116 {r : Nat} (right : Program 2 r) (roots : List (Config 2 4 r)) (el er : Bool)
    {s : Config 2 4 r} (h : Reach (⟨new_w116, right, roots, el, er⟩ : Network 2 4 r) s) :
    Reach (⟨old_w116, right, roots, el, er⟩ : Network 2 4 r) s :=
  reach_refinement ⟨new_w116, right, roots, el, er⟩ ⟨old_w116, right, roots, el, er⟩ sim_w116
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w116l : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.neg (.read 0))) 1)
  | ⟨1, _⟩ => (.branch (.neg (.conj (.read 1) (.read 1))) 1 3)
  | ⟨2, _⟩ => (.atomicTestWrite (.conj (.conj (.read 0) (.read 1)) (.read 1)) 0 (.neg (.neg (.read 0))) 1 3)
  | ⟨3, _⟩ => (.atomicTestWrite (.read 1) 0 (.neg (.neg (.read 0))) 1 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w116l : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.neg (.read 0))) 1)
  | ⟨1, _⟩ => (.branch (.neg (.conj (.read 1) (.read 1))) 1 3)
  | ⟨2, _⟩ => (.branch (.conj (.conj (.read 0) (.read 1)) (.read 1)) 0 3)
  | ⟨3, _⟩ => (.branch (.read 1) 0 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w116l : LocalSimulation new_w116l old_w116l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w116l old_w116l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.neg (.neg (.read 0))) 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w116l old_w116l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.neg (.conj (.read 1) (.read 1))) 1 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w116l old_w116l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.conj (.conj (.read 0) (.read 1)) (.read 1)) 0 (.neg (.neg (.read 0))) 1 3 0 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w116l old_w116l ⟨3, by decide⟩ from learned_3_general _ _ 3 (.read 1) 0 (.neg (.neg (.read 0))) 1 1 0 rfl rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w116l {r : Nat} (right : Program 2 r) (roots : List (Config 2 4 r)) (el er : Bool)
    {s : Config 2 4 r} (h : Reach (⟨new_w116l, right, roots, el, er⟩ : Network 2 4 r) s) :
    Reach (⟨old_w116l, right, roots, el, er⟩ : Network 2 4 r) s :=
  reach_refinement ⟨new_w116l, right, roots, el, er⟩ ⟨old_w116l, right, roots, el, er⟩ sim_w116l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w120 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.conj (.read 1) (.read 1))) 3)
  | ⟨1, _⟩ => (.jump 5)
  | ⟨2, _⟩ => (.atomicTestWrite (.neg (.neg (.read 1))) 1 (.read 1) 2 2)
  | ⟨3, _⟩ => (.write 1 (.read 0) 3)
  | ⟨4, _⟩ => (.write 0 (.read 0) 6)
  | ⟨5, _⟩ => (.branch (.read 0) 2 2)
  | ⟨6, _⟩ => (.write 1 (.read 1) 2)
  | ⟨7, _⟩ => (.write 1 (.read 0) 0)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w120 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.conj (.read 1) (.read 1))) 3)
  | ⟨1, _⟩ => (.jump 5)
  | ⟨2, _⟩ => (.branch (.neg (.neg (.read 1))) 6 2)
  | ⟨3, _⟩ => (.write 1 (.read 0) 3)
  | ⟨4, _⟩ => (.write 0 (.read 0) 6)
  | ⟨5, _⟩ => (.branch (.read 0) 2 2)
  | ⟨6, _⟩ => (.write 1 (.read 1) 2)
  | ⟨7, _⟩ => (.write 1 (.read 0) 0)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w120 : LocalSimulation new_w120 old_w120 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w120 old_w120 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w120 old_w120 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w120 old_w120 ⟨2, by decide⟩ from pc_fuse _ _ _ 6 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w120 old_w120 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w120 old_w120 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w120 old_w120 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w120 old_w120 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w120 old_w120 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w120 {r : Nat} (right : Program 2 r) (roots : List (Config 2 8 r)) (el er : Bool)
    {s : Config 2 8 r} (h : Reach (⟨new_w120, right, roots, el, er⟩ : Network 2 8 r) s) :
    Reach (⟨old_w120, right, roots, el, er⟩ : Network 2 8 r) s :=
  reach_refinement ⟨new_w120, right, roots, el, er⟩ ⟨old_w120, right, roots, el, er⟩ sim_w120
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w120l : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.conj (.read 1) (.read 1))) 3)
  | ⟨1, _⟩ => (.jump 5)
  | ⟨2, _⟩ => (.atomicTestWrite (.neg (.neg (.read 1))) 1 (.read 1) 2 2)
  | ⟨3, _⟩ => (.write 1 (.read 0) 3)
  | ⟨4, _⟩ => (.write 0 (.read 0) 6)
  | ⟨5, _⟩ => (.branch (.read 0) 2 2)
  | ⟨6, _⟩ => (.write 1 (.read 1) 2)
  | ⟨7, _⟩ => (.write 1 (.read 0) 0)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w120l : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.conj (.read 1) (.read 1))) 3)
  | ⟨1, _⟩ => (.jump 5)
  | ⟨2, _⟩ => (.branch (.neg (.neg (.read 1))) 6 2)
  | ⟨3, _⟩ => (.write 1 (.read 0) 3)
  | ⟨4, _⟩ => (.write 0 (.read 0) 6)
  | ⟨5, _⟩ => (.branch (.read 0) 2 2)
  | ⟨6, _⟩ => (.write 1 (.read 1) 2)
  | ⟨7, _⟩ => (.write 1 (.read 0) 0)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w120l : LocalSimulation new_w120l old_w120l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w120l old_w120l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.neg (.conj (.read 1) (.read 1))) 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w120l old_w120l ⟨1, by decide⟩ from learned_2_general _ _ 1 5 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w120l old_w120l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.neg (.neg (.read 1))) 1 (.read 1) 2 2 6 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w120l old_w120l ⟨3, by decide⟩ from learned_0_general _ _ 3 1 (.read 0) 3 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w120l old_w120l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.read 0) 6 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w120l old_w120l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.read 0) 2 2 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w120l old_w120l ⟨6, by decide⟩ from learned_0_general _ _ 6 1 (.read 1) 2 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w120l old_w120l ⟨7, by decide⟩ from learned_0_general _ _ 7 1 (.read 0) 0 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w120l {r : Nat} (right : Program 2 r) (roots : List (Config 2 8 r)) (el er : Bool)
    {s : Config 2 8 r} (h : Reach (⟨new_w120l, right, roots, el, er⟩ : Network 2 8 r) s) :
    Reach (⟨old_w120l, right, roots, el, er⟩ : Network 2 8 r) s :=
  reach_refinement ⟨new_w120l, right, roots, el, er⟩ ⟨old_w120l, right, roots, el, er⟩ sim_w120l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w123 : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.read 0) (.neg (.read 0))) 1 4)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.jump 4)
  | ⟨3, _⟩ => (.branch (.disj (.neg (.read 0)) (.read 0)) 4 2)
  | ⟨4, _⟩ => (.write 0 (.read 0) 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w123 : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.read 0) (.neg (.read 0))) 1 4)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.jump 3)
  | ⟨3, _⟩ => (.branch (.disj (.neg (.read 0)) (.read 0)) 4 2)
  | ⟨4, _⟩ => (.write 0 (.read 0) 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w123 : LocalSimulation new_w123 old_w123 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w123 old_w123 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w123 old_w123 ⟨1, by decide⟩ from pc_thread _ _ _ 2 _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w123 old_w123 ⟨2, by decide⟩ from checkPc_sound _ _ _ 10 (by decide))
    | ⟨3, _⟩ => (show PcSim new_w123 old_w123 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w123 old_w123 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w123 {r : Nat} (right : Program 1 r) (roots : List (Config 1 5 r)) (el er : Bool)
    {s : Config 1 5 r} (h : Reach (⟨new_w123, right, roots, el, er⟩ : Network 1 5 r) s) :
    Reach (⟨old_w123, right, roots, el, er⟩ : Network 1 5 r) s :=
  reach_refinement ⟨new_w123, right, roots, el, er⟩ ⟨old_w123, right, roots, el, er⟩ sim_w123
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w123l : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.read 0) (.neg (.read 0))) 1 4)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.jump 4)
  | ⟨3, _⟩ => (.branch (.disj (.neg (.read 0)) (.read 0)) 4 2)
  | ⟨4, _⟩ => (.write 0 (.read 0) 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w123l : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.read 0) (.neg (.read 0))) 1 4)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.jump 3)
  | ⟨3, _⟩ => (.branch (.disj (.neg (.read 0)) (.read 0)) 4 2)
  | ⟨4, _⟩ => (.write 0 (.read 0) 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w123l : LocalSimulation new_w123l old_w123l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w123l old_w123l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.disj (.read 0) (.neg (.read 0))) 1 4 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w123l old_w123l ⟨1, by decide⟩ from learned_14_general _ _ 1 3 2 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w123l old_w123l ⟨2, by decide⟩ from checkPc_sound _ _ _ 10 (by decide))
    | ⟨3, _⟩ => (show PcSim new_w123l old_w123l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.disj (.neg (.read 0)) (.read 0)) 4 2 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w123l old_w123l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.read 0) 2 rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w123l {r : Nat} (right : Program 1 r) (roots : List (Config 1 5 r)) (el er : Bool)
    {s : Config 1 5 r} (h : Reach (⟨new_w123l, right, roots, el, er⟩ : Network 1 5 r) s) :
    Reach (⟨old_w123l, right, roots, el, er⟩ : Network 1 5 r) s :=
  reach_refinement ⟨new_w123l, right, roots, el, er⟩ ⟨old_w123l, right, roots, el, er⟩ sim_w123l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w124 : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.constant false)) 6)
  | ⟨1, _⟩ => (.write 0 (.read 0) 5)
  | ⟨2, _⟩ => (.branch (.read 0) 5 6)
  | ⟨3, _⟩ => (.write 0 (.neg (.neg (.read 0))) 4)
  | ⟨4, _⟩ => (.atomicTestWrite (.neg (.constant true)) 0 (.read 0) 5 3)
  | ⟨5, _⟩ => (.branch (.neg (.read 0)) 6 5)
  | ⟨6, _⟩ => (.branch (.read 0) 5 0)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w124 : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.constant false) 6)
  | ⟨1, _⟩ => (.write 0 (.read 0) 5)
  | ⟨2, _⟩ => (.branch (.read 0) 5 6)
  | ⟨3, _⟩ => (.write 0 (.neg (.neg (.read 0))) 4)
  | ⟨4, _⟩ => (.branch (.neg (.constant true)) 1 3)
  | ⟨5, _⟩ => (.branch (.neg (.read 0)) 6 5)
  | ⟨6, _⟩ => (.branch (.read 0) 5 0)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def part_w124 : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.constant false)) 6)
  | ⟨1, _⟩ => (.write 0 (.read 0) 5)
  | ⟨2, _⟩ => (.branch (.read 0) 5 6)
  | ⟨3, _⟩ => (.write 0 (.neg (.neg (.read 0))) 4)
  | ⟨4, _⟩ => (.atomicTestWrite (.neg (.constant true)) 0 (.read 0) 5 3)
  | ⟨5, _⟩ => (.branch (.neg (.read 0)) 6 5)
  | ⟨6, _⟩ => (.branch (.read 0) 5 0)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def netN_w124 : Network 1 7 7 := ⟨new_w124, part_w124, [⟨0, 0, 0⟩], true, true⟩
def netO_w124 : Network 1 7 7 := ⟨old_w124, part_w124, [⟨0, 0, 0⟩], true, true⟩
def reachO_w124 : List (Config 1 7 7) := [⟨0, 0, 0⟩, ⟨0, 5, 0⟩, ⟨0, 5, 1⟩, ⟨0, 6, 0⟩, ⟨0, 6, 1⟩, ⟨5, 5, 1⟩, ⟨5, 6, 1⟩, ⟨6, 0, 0⟩, ⟨6, 5, 0⟩, ⟨6, 5, 1⟩, ⟨6, 6, 0⟩, ⟨6, 6, 1⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w124 :
    Reach netN_w124 (⟨5, 0, 1⟩ : Config 1 7 7) ∧
      ¬ Reach netO_w124 (⟨5, 0, 1⟩ : Config 1 7 7) :=
  ⟨reach_of_trace netN_w124 [⟨0, 0, 0⟩, ⟨6, 0, 1⟩, ⟨5, 0, 1⟩] _ (by decide),
   unreach_of_check netO_w124 reachO_w124 _ (by decide)⟩

def new_w125 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.jump 7)
  | ⟨2, _⟩ => (.write 0 (.read 2) 7)
  | ⟨3, _⟩ => (.atomicTestWrite (.read 1) 0 (.read 2) 7 1)
  | ⟨4, _⟩ => (.write 0 (.constant true) 3)
  | ⟨5, _⟩ => (.write 0 (.read 1) 7)
  | ⟨6, _⟩ => (.atomicTestWrite (.read 1) 0 (.read 2) 7 1)
  | ⟨7, _⟩ => (.jump 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w125 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.jump 7)
  | ⟨2, _⟩ => (.write 0 (.read 2) 7)
  | ⟨3, _⟩ => (.branch (.read 1) 2 1)
  | ⟨4, _⟩ => (.write 0 (.constant true) 3)
  | ⟨5, _⟩ => (.write 0 (.read 1) 7)
  | ⟨6, _⟩ => (.branch (.read 1) 2 1)
  | ⟨7, _⟩ => (.jump 1)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w125 : LocalSimulation new_w125 old_w125 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w125 old_w125 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w125 old_w125 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w125 old_w125 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w125 old_w125 ⟨3, by decide⟩ from pc_fuse _ _ _ 2 _ _ _ _ _ rfl rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w125 old_w125 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w125 old_w125 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w125 old_w125 ⟨6, by decide⟩ from pc_fuse _ _ _ 2 _ _ _ _ _ rfl rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w125 old_w125 ⟨7, by decide⟩ from pc_thread _ _ _ 1 _ rfl rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w125 {r : Nat} (right : Program 3 r) (roots : List (Config 3 8 r)) (el er : Bool)
    {s : Config 3 8 r} (h : Reach (⟨new_w125, right, roots, el, er⟩ : Network 3 8 r) s) :
    Reach (⟨old_w125, right, roots, el, er⟩ : Network 3 8 r) s :=
  reach_refinement ⟨new_w125, right, roots, el, er⟩ ⟨old_w125, right, roots, el, er⟩ sim_w125
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w125l : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.jump 7)
  | ⟨2, _⟩ => (.write 0 (.read 2) 7)
  | ⟨3, _⟩ => (.atomicTestWrite (.read 1) 0 (.read 2) 7 1)
  | ⟨4, _⟩ => (.write 0 (.constant true) 3)
  | ⟨5, _⟩ => (.write 0 (.read 1) 7)
  | ⟨6, _⟩ => (.atomicTestWrite (.read 1) 0 (.read 2) 7 1)
  | ⟨7, _⟩ => (.jump 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w125l : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.jump 7)
  | ⟨2, _⟩ => (.write 0 (.read 2) 7)
  | ⟨3, _⟩ => (.branch (.read 1) 2 1)
  | ⟨4, _⟩ => (.write 0 (.constant true) 3)
  | ⟨5, _⟩ => (.write 0 (.read 1) 7)
  | ⟨6, _⟩ => (.branch (.read 1) 2 1)
  | ⟨7, _⟩ => (.jump 1)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w125l : LocalSimulation new_w125l old_w125l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w125l old_w125l ⟨0, by decide⟩ from learned_2_general _ _ 0 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w125l old_w125l ⟨1, by decide⟩ from learned_2_general _ _ 1 7 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w125l old_w125l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.read 2) 7 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w125l old_w125l ⟨3, by decide⟩ from learned_3_general _ _ 3 (.read 1) 0 (.read 2) 7 1 2 rfl rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w125l old_w125l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.constant true) 3 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w125l old_w125l ⟨5, by decide⟩ from learned_0_general _ _ 5 0 (.read 1) 7 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w125l old_w125l ⟨6, by decide⟩ from learned_3_general _ _ 6 (.read 1) 0 (.read 2) 7 1 2 rfl rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w125l old_w125l ⟨7, by decide⟩ from learned_5_general _ _ 7 rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w125l {r : Nat} (right : Program 3 r) (roots : List (Config 3 8 r)) (el er : Bool)
    {s : Config 3 8 r} (h : Reach (⟨new_w125l, right, roots, el, er⟩ : Network 3 8 r) s) :
    Reach (⟨old_w125l, right, roots, el, er⟩ : Network 3 8 r) s :=
  reach_refinement ⟨new_w125l, right, roots, el, er⟩ ⟨old_w125l, right, roots, el, er⟩ sim_w125l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w126 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.neg (.read 2)) 3)
  | ⟨1, _⟩ => (.branch (.disj (.neg (.constant true)) (.conj (.read 2) (.read 0))) 0 0)
  | ⟨2, _⟩ => (.branch (.constant false) 0 0)
  | ⟨3, _⟩ => (.atomicTestWrite (.constant false) 2 (.read 2) 3 2)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w126 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.read 2) 3)
  | ⟨1, _⟩ => (.branch (.disj (.neg (.constant true)) (.conj (.read 2) (.read 0))) 0 0)
  | ⟨2, _⟩ => (.branch (.constant false) 0 0)
  | ⟨3, _⟩ => (.branch (.constant false) 0 2)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def part_w126 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.read 2) 3)
  | ⟨1, _⟩ => (.branch (.disj (.neg (.constant true)) (.conj (.read 2) (.read 0))) 0 0)
  | ⟨2, _⟩ => (.branch (.constant false) 0 0)
  | ⟨3, _⟩ => (.branch (.constant false) 0 2)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def netN_w126 : Network 3 4 4 := ⟨new_w126, part_w126, [⟨0, 0, 0⟩], true, true⟩
def netO_w126 : Network 3 4 4 := ⟨old_w126, part_w126, [⟨0, 0, 0⟩], true, true⟩
def reachO_w126 : List (Config 3 4 4) := [⟨0, 0, 0⟩, ⟨0, 2, 0⟩, ⟨0, 3, 0⟩, ⟨2, 0, 0⟩, ⟨2, 2, 0⟩, ⟨2, 3, 0⟩, ⟨3, 0, 0⟩, ⟨3, 2, 0⟩, ⟨3, 3, 0⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w126 :
    Reach netN_w126 (⟨0, 0, 4⟩ : Config 3 4 4) ∧
      ¬ Reach netO_w126 (⟨0, 0, 4⟩ : Config 3 4 4) :=
  ⟨reach_of_trace netN_w126 [⟨0, 0, 0⟩, ⟨3, 0, 4⟩, ⟨2, 0, 4⟩, ⟨0, 0, 4⟩] _ (by decide),
   unreach_of_check netO_w126 reachO_w126 _ (by decide)⟩

def new_w127 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant true) 5 0)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 2) 0 (.read 2) 3 0)
  | ⟨2, _⟩ => (.write 2 (.conj (.read 0) (.constant true)) 0)
  | ⟨3, _⟩ => (.branch (.neg (.neg (.read 1))) 0 3)
  | ⟨4, _⟩ => (.branch (.read 2) 3 4)
  | ⟨5, _⟩ => .halt
  | ⟨6, _⟩ => (.branch (.read 2) 6 1)
  | ⟨7, _⟩ => (.write 0 (.read 2) 3)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w127 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant true) 5 0)
  | ⟨1, _⟩ => (.branch (.read 2) 7 0)
  | ⟨2, _⟩ => (.write 2 (.conj (.read 0) (.constant true)) 0)
  | ⟨3, _⟩ => (.branch (.neg (.neg (.read 1))) 0 3)
  | ⟨4, _⟩ => (.branch (.read 2) 3 4)
  | ⟨5, _⟩ => .halt
  | ⟨6, _⟩ => (.branch (.read 2) 6 1)
  | ⟨7, _⟩ => (.write 0 (.read 2) 3)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w127 : LocalSimulation new_w127 old_w127 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w127 old_w127 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w127 old_w127 ⟨1, by decide⟩ from pc_fuse _ _ _ 7 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w127 old_w127 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w127 old_w127 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w127 old_w127 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w127 old_w127 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w127 old_w127 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w127 old_w127 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w127 {r : Nat} (right : Program 3 r) (roots : List (Config 3 8 r)) (el er : Bool)
    {s : Config 3 8 r} (h : Reach (⟨new_w127, right, roots, el, er⟩ : Network 3 8 r) s) :
    Reach (⟨old_w127, right, roots, el, er⟩ : Network 3 8 r) s :=
  reach_refinement ⟨new_w127, right, roots, el, er⟩ ⟨old_w127, right, roots, el, er⟩ sim_w127
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w127l : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant true) 5 0)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 2) 0 (.read 2) 3 0)
  | ⟨2, _⟩ => (.write 2 (.conj (.read 0) (.constant true)) 0)
  | ⟨3, _⟩ => (.branch (.neg (.neg (.read 1))) 0 3)
  | ⟨4, _⟩ => (.branch (.read 2) 3 4)
  | ⟨5, _⟩ => .halt
  | ⟨6, _⟩ => (.branch (.read 2) 6 1)
  | ⟨7, _⟩ => (.write 0 (.read 2) 3)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w127l : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant true) 5 0)
  | ⟨1, _⟩ => (.branch (.read 2) 7 0)
  | ⟨2, _⟩ => (.write 2 (.conj (.read 0) (.constant true)) 0)
  | ⟨3, _⟩ => (.branch (.neg (.neg (.read 1))) 0 3)
  | ⟨4, _⟩ => (.branch (.read 2) 3 4)
  | ⟨5, _⟩ => .halt
  | ⟨6, _⟩ => (.branch (.read 2) 6 1)
  | ⟨7, _⟩ => (.write 0 (.read 2) 3)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w127l : LocalSimulation new_w127l old_w127l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w127l old_w127l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.constant true) 5 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w127l old_w127l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.read 2) 0 (.read 2) 3 0 7 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w127l old_w127l ⟨2, by decide⟩ from learned_0_general _ _ 2 2 (.conj (.read 0) (.constant true)) 0 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w127l old_w127l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.neg (.neg (.read 1))) 0 3 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w127l old_w127l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.read 2) 3 4 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w127l old_w127l ⟨5, by decide⟩ from learned_4_general _ _ 5 rfl)
    | ⟨6, _⟩ => (show PcSim new_w127l old_w127l ⟨6, by decide⟩ from learned_1_general _ _ 6 (.read 2) 6 1 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w127l old_w127l ⟨7, by decide⟩ from learned_0_general _ _ 7 0 (.read 2) 3 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w127l {r : Nat} (right : Program 3 r) (roots : List (Config 3 8 r)) (el er : Bool)
    {s : Config 3 8 r} (h : Reach (⟨new_w127l, right, roots, el, er⟩ : Network 3 8 r) s) :
    Reach (⟨old_w127l, right, roots, el, er⟩ : Network 3 8 r) s :=
  reach_refinement ⟨new_w127l, right, roots, el, er⟩ ⟨old_w127l, right, roots, el, er⟩ sim_w127l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w130 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.write 2 (.conj (.conj (.read 1) (.read 1)) (.read 1)) 1)
  | ⟨2, _⟩ => (.atomicTestWrite (.neg (.neg (.read 0))) 2 (.conj (.conj (.read 1) (.read 1)) (.read 1)) 1 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w130 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.write 2 (.conj (.conj (.read 1) (.read 1)) (.read 1)) 1)
  | ⟨2, _⟩ => (.branch (.neg (.neg (.read 0))) 1 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w130 : LocalSimulation new_w130 old_w130 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w130 old_w130 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w130 old_w130 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w130 old_w130 ⟨2, by decide⟩ from pc_fuse _ _ _ 1 _ _ _ _ _ rfl rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w130 {r : Nat} (right : Program 3 r) (roots : List (Config 3 3 r)) (el er : Bool)
    {s : Config 3 3 r} (h : Reach (⟨new_w130, right, roots, el, er⟩ : Network 3 3 r) s) :
    Reach (⟨old_w130, right, roots, el, er⟩ : Network 3 3 r) s :=
  reach_refinement ⟨new_w130, right, roots, el, er⟩ ⟨old_w130, right, roots, el, er⟩ sim_w130
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w130l : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.write 2 (.conj (.conj (.read 1) (.read 1)) (.read 1)) 1)
  | ⟨2, _⟩ => (.atomicTestWrite (.neg (.neg (.read 0))) 2 (.conj (.conj (.read 1) (.read 1)) (.read 1)) 1 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w130l : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.write 2 (.conj (.conj (.read 1) (.read 1)) (.read 1)) 1)
  | ⟨2, _⟩ => (.branch (.neg (.neg (.read 0))) 1 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w130l : LocalSimulation new_w130l old_w130l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w130l old_w130l ⟨0, by decide⟩ from learned_4_general _ _ 0 rfl)
    | ⟨1, _⟩ => (show PcSim new_w130l old_w130l ⟨1, by decide⟩ from learned_0_general _ _ 1 2 (.conj (.conj (.read 1) (.read 1)) (.read 1)) 1 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w130l old_w130l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.neg (.neg (.read 0))) 2 (.conj (.conj (.read 1) (.read 1)) (.read 1)) 1 2 1 rfl rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w130l {r : Nat} (right : Program 3 r) (roots : List (Config 3 3 r)) (el er : Bool)
    {s : Config 3 3 r} (h : Reach (⟨new_w130l, right, roots, el, er⟩ : Network 3 3 r) s) :
    Reach (⟨old_w130l, right, roots, el, er⟩ : Network 3 3 r) s :=
  reach_refinement ⟨new_w130l, right, roots, el, er⟩ ⟨old_w130l, right, roots, el, er⟩ sim_w130l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w132 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.neg (.conj (.conj (.read 1) (.constant true)) (.disj (.read 0) (.constant true)))) 3)
  | ⟨1, _⟩ => (.jump 0)
  | ⟨2, _⟩ => (.atomicTestWrite (.conj (.disj (.read 1) (.read 0)) (.read 0)) 1 (.read 1) 4 6)
  | ⟨3, _⟩ => (.write 0 (.neg (.neg (.constant false))) 0)
  | ⟨4, _⟩ => (.jump 1)
  | ⟨5, _⟩ => (.jump 1)
  | ⟨6, _⟩ => (.write 1 (.read 1) 4)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w132 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.conj (.conj (.read 1) (.constant true)) (.disj (.read 0) (.constant true))) 3)
  | ⟨1, _⟩ => (.jump 0)
  | ⟨2, _⟩ => (.branch (.conj (.disj (.read 1) (.read 0)) (.read 0)) 6 6)
  | ⟨3, _⟩ => (.write 0 (.neg (.neg (.constant false))) 0)
  | ⟨4, _⟩ => (.jump 5)
  | ⟨5, _⟩ => (.jump 1)
  | ⟨6, _⟩ => (.write 1 (.read 1) 4)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def part_w132 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.conj (.conj (.read 1) (.constant true)) (.disj (.read 0) (.constant true))) 3)
  | ⟨1, _⟩ => (.jump 0)
  | ⟨2, _⟩ => (.branch (.conj (.disj (.read 1) (.read 0)) (.read 0)) 6 6)
  | ⟨3, _⟩ => (.write 0 (.neg (.neg (.constant false))) 0)
  | ⟨4, _⟩ => (.jump 5)
  | ⟨5, _⟩ => (.jump 1)
  | ⟨6, _⟩ => (.write 1 (.read 1) 4)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def netN_w132 : Network 2 7 7 := ⟨new_w132, part_w132, [⟨0, 0, 0⟩], true, true⟩
def netO_w132 : Network 2 7 7 := ⟨old_w132, part_w132, [⟨0, 0, 0⟩], true, true⟩
def reachO_w132 : List (Config 2 7 7) := [⟨0, 0, 0⟩, ⟨0, 3, 0⟩, ⟨3, 0, 0⟩, ⟨3, 3, 0⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w132 :
    Reach netN_w132 (⟨0, 0, 2⟩ : Config 2 7 7) ∧
      ¬ Reach netO_w132 (⟨0, 0, 2⟩ : Config 2 7 7) :=
  ⟨reach_of_trace netN_w132 [⟨0, 0, 0⟩, ⟨3, 0, 2⟩, ⟨0, 0, 2⟩] _ (by decide),
   unreach_of_check netO_w132 reachO_w132 _ (by decide)⟩

def new_w134 : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.read 0) 5)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 1 (.read 2) 3)
  | ⟨3, _⟩ => (.branch (.conj (.read 0) (.read 2)) 3 4)
  | ⟨4, _⟩ => (.write 0 (.read 2) 3)
  | ⟨5, _⟩ => .halt
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w134 : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.read 0) 5)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 1 (.read 2) 3)
  | ⟨3, _⟩ => (.branch (.conj (.read 0) (.read 2)) 3 4)
  | ⟨4, _⟩ => (.write 0 (.read 2) 3)
  | ⟨5, _⟩ => .halt
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w134 : LocalSimulation new_w134 old_w134 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w134 old_w134 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w134 old_w134 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w134 old_w134 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w134 old_w134 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w134 old_w134 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w134 old_w134 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w134 {r : Nat} (right : Program 3 r) (roots : List (Config 3 6 r)) (el er : Bool)
    {s : Config 3 6 r} (h : Reach (⟨new_w134, right, roots, el, er⟩ : Network 3 6 r) s) :
    Reach (⟨old_w134, right, roots, el, er⟩ : Network 3 6 r) s :=
  reach_refinement ⟨new_w134, right, roots, el, er⟩ ⟨old_w134, right, roots, el, er⟩ sim_w134
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w134l : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.read 0) 5)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 1 (.read 2) 3)
  | ⟨3, _⟩ => (.branch (.conj (.read 0) (.read 2)) 3 4)
  | ⟨4, _⟩ => (.write 0 (.read 2) 3)
  | ⟨5, _⟩ => .halt
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w134l : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.read 0) 5)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 1 (.read 2) 3)
  | ⟨3, _⟩ => (.branch (.conj (.read 0) (.read 2)) 3 4)
  | ⟨4, _⟩ => (.write 0 (.read 2) 3)
  | ⟨5, _⟩ => .halt
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w134l : LocalSimulation new_w134l old_w134l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w134l old_w134l ⟨0, by decide⟩ from learned_0_general _ _ 0 2 (.read 0) 5 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w134l old_w134l ⟨1, by decide⟩ from learned_4_general _ _ 1 rfl)
    | ⟨2, _⟩ => (show PcSim new_w134l old_w134l ⟨2, by decide⟩ from learned_0_general _ _ 2 1 (.read 2) 3 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w134l old_w134l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.conj (.read 0) (.read 2)) 3 4 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w134l old_w134l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.read 2) 3 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w134l old_w134l ⟨5, by decide⟩ from learned_4_general _ _ 5 rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w134l {r : Nat} (right : Program 3 r) (roots : List (Config 3 6 r)) (el er : Bool)
    {s : Config 3 6 r} (h : Reach (⟨new_w134l, right, roots, el, er⟩ : Network 3 6 r) s) :
    Reach (⟨old_w134l, right, roots, el, er⟩ : Network 3 6 r) s :=
  reach_refinement ⟨new_w134l, right, roots, el, er⟩ ⟨old_w134l, right, roots, el, er⟩ sim_w134l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w137 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.disj (.read 0) (.neg (.read 0))) 0 (.conj (.constant false) (.disj (.read 0) (.read 0))) 7 2)
  | ⟨1, _⟩ => (.branch (.read 0) 2 4)
  | ⟨2, _⟩ => (.jump 6)
  | ⟨3, _⟩ => (.jump 6)
  | ⟨4, _⟩ => (.branch (.neg (.disj (.read 0) (.read 0))) 0 7)
  | ⟨5, _⟩ => (.write 0 (.conj (.constant false) (.disj (.read 0) (.read 0))) 7)
  | ⟨6, _⟩ => (.write 0 (.conj (.conj (.constant false) (.read 0)) (.neg (.constant true))) 0)
  | ⟨7, _⟩ => (.write 0 (.read 0) 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w137 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.read 0) (.neg (.read 0))) 5 2)
  | ⟨1, _⟩ => (.branch (.read 0) 2 4)
  | ⟨2, _⟩ => (.jump 3)
  | ⟨3, _⟩ => (.jump 6)
  | ⟨4, _⟩ => (.branch (.neg (.disj (.read 0) (.read 0))) 0 7)
  | ⟨5, _⟩ => (.write 0 (.conj (.constant false) (.disj (.read 0) (.read 0))) 7)
  | ⟨6, _⟩ => (.write 0 (.conj (.conj (.constant false) (.read 0)) (.neg (.constant true))) 0)
  | ⟨7, _⟩ => (.write 0 (.read 0) 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w137 : LocalSimulation new_w137 old_w137 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w137 old_w137 ⟨0, by decide⟩ from pc_fuse _ _ _ 5 _ _ _ _ _ rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w137 old_w137 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w137 old_w137 ⟨2, by decide⟩ from pc_thread _ _ _ 3 _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w137 old_w137 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w137 old_w137 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w137 old_w137 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w137 old_w137 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w137 old_w137 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w137 {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w137, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w137, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w137, right, roots, el, er⟩ ⟨old_w137, right, roots, el, er⟩ sim_w137
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w137l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.disj (.read 0) (.neg (.read 0))) 0 (.conj (.constant false) (.disj (.read 0) (.read 0))) 7 2)
  | ⟨1, _⟩ => (.branch (.read 0) 2 4)
  | ⟨2, _⟩ => (.jump 6)
  | ⟨3, _⟩ => (.jump 6)
  | ⟨4, _⟩ => (.branch (.neg (.disj (.read 0) (.read 0))) 0 7)
  | ⟨5, _⟩ => (.write 0 (.conj (.constant false) (.disj (.read 0) (.read 0))) 7)
  | ⟨6, _⟩ => (.write 0 (.conj (.conj (.constant false) (.read 0)) (.neg (.constant true))) 0)
  | ⟨7, _⟩ => (.write 0 (.read 0) 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w137l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.read 0) (.neg (.read 0))) 5 2)
  | ⟨1, _⟩ => (.branch (.read 0) 2 4)
  | ⟨2, _⟩ => (.jump 3)
  | ⟨3, _⟩ => (.jump 6)
  | ⟨4, _⟩ => (.branch (.neg (.disj (.read 0) (.read 0))) 0 7)
  | ⟨5, _⟩ => (.write 0 (.conj (.constant false) (.disj (.read 0) (.read 0))) 7)
  | ⟨6, _⟩ => (.write 0 (.conj (.conj (.constant false) (.read 0)) (.neg (.constant true))) 0)
  | ⟨7, _⟩ => (.write 0 (.read 0) 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w137l : LocalSimulation new_w137l old_w137l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w137l old_w137l ⟨0, by decide⟩ from learned_3_general _ _ 0 (.disj (.read 0) (.neg (.read 0))) 0 (.conj (.constant false) (.disj (.read 0) (.read 0))) 7 2 5 rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w137l old_w137l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.read 0) 2 4 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w137l old_w137l ⟨2, by decide⟩ from learned_14_general _ _ 2 6 3 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w137l old_w137l ⟨3, by decide⟩ from learned_2_general _ _ 3 6 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w137l old_w137l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.neg (.disj (.read 0) (.read 0))) 0 7 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w137l old_w137l ⟨5, by decide⟩ from learned_0_general _ _ 5 0 (.conj (.constant false) (.disj (.read 0) (.read 0))) 7 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w137l old_w137l ⟨6, by decide⟩ from learned_0_general _ _ 6 0 (.conj (.conj (.constant false) (.read 0)) (.neg (.constant true))) 0 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w137l old_w137l ⟨7, by decide⟩ from learned_0_general _ _ 7 0 (.read 0) 7 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w137l {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w137l, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w137l, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w137l, right, roots, el, er⟩ ⟨old_w137l, right, roots, el, er⟩ sim_w137l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w142 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 0 3)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 2 (.neg (.disj (.read 1) (.read 2))) 1)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w142 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 0 3)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 2 (.neg (.disj (.read 1) (.read 2))) 1)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w142 : LocalSimulation new_w142 old_w142 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w142 old_w142 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w142 old_w142 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w142 old_w142 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w142 old_w142 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w142 {r : Nat} (right : Program 3 r) (roots : List (Config 3 4 r)) (el er : Bool)
    {s : Config 3 4 r} (h : Reach (⟨new_w142, right, roots, el, er⟩ : Network 3 4 r) s) :
    Reach (⟨old_w142, right, roots, el, er⟩ : Network 3 4 r) s :=
  reach_refinement ⟨new_w142, right, roots, el, er⟩ ⟨old_w142, right, roots, el, er⟩ sim_w142
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w142l : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 0 3)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 2 (.neg (.disj (.read 1) (.read 2))) 1)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w142l : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 0 3)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 2 (.neg (.disj (.read 1) (.read 2))) 1)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w142l : LocalSimulation new_w142l old_w142l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w142l old_w142l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.read 0) 0 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w142l old_w142l ⟨1, by decide⟩ from learned_4_general _ _ 1 rfl)
    | ⟨2, _⟩ => (show PcSim new_w142l old_w142l ⟨2, by decide⟩ from learned_0_general _ _ 2 2 (.neg (.disj (.read 1) (.read 2))) 1 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w142l old_w142l ⟨3, by decide⟩ from learned_2_general _ _ 3 1 rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w142l {r : Nat} (right : Program 3 r) (roots : List (Config 3 4 r)) (el er : Bool)
    {s : Config 3 4 r} (h : Reach (⟨new_w142l, right, roots, el, er⟩ : Network 3 4 r) s) :
    Reach (⟨old_w142l, right, roots, el, er⟩ : Network 3 4 r) s :=
  reach_refinement ⟨new_w142l, right, roots, el, er⟩ ⟨old_w142l, right, roots, el, er⟩ sim_w142l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w145 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.write 0 (.disj (.conj (.read 0) (.read 0)) (.constant false)) 3)
  | ⟨4, _⟩ => (.atomicTestWrite (.neg (.disj (.read 0) (.read 0))) 0 (.disj (.conj (.read 0) (.read 0)) (.constant false)) 3 1)
  | ⟨5, _⟩ => (.jump 3)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w145 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.write 0 (.disj (.conj (.read 0) (.read 0)) (.constant false)) 3)
  | ⟨4, _⟩ => (.branch (.neg (.disj (.read 0) (.read 0))) 3 1)
  | ⟨5, _⟩ => (.jump 3)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w145 : LocalSimulation new_w145 old_w145 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w145 old_w145 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w145 old_w145 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w145 old_w145 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w145 old_w145 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w145 old_w145 ⟨4, by decide⟩ from pc_fuse _ _ _ 3 _ _ _ _ _ rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w145 old_w145 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w145 {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w145, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w145, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w145, right, roots, el, er⟩ ⟨old_w145, right, roots, el, er⟩ sim_w145
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w145l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.write 0 (.disj (.conj (.read 0) (.read 0)) (.constant false)) 3)
  | ⟨4, _⟩ => (.atomicTestWrite (.neg (.disj (.read 0) (.read 0))) 0 (.disj (.conj (.read 0) (.read 0)) (.constant false)) 3 1)
  | ⟨5, _⟩ => (.jump 3)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w145l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.write 0 (.disj (.conj (.read 0) (.read 0)) (.constant false)) 3)
  | ⟨4, _⟩ => (.branch (.neg (.disj (.read 0) (.read 0))) 3 1)
  | ⟨5, _⟩ => (.jump 3)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w145l : LocalSimulation new_w145l old_w145l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w145l old_w145l ⟨0, by decide⟩ from learned_2_general _ _ 0 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w145l old_w145l ⟨1, by decide⟩ from learned_2_general _ _ 1 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w145l old_w145l ⟨2, by decide⟩ from learned_4_general _ _ 2 rfl)
    | ⟨3, _⟩ => (show PcSim new_w145l old_w145l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.disj (.conj (.read 0) (.read 0)) (.constant false)) 3 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w145l old_w145l ⟨4, by decide⟩ from learned_3_general _ _ 4 (.neg (.disj (.read 0) (.read 0))) 0 (.disj (.conj (.read 0) (.read 0)) (.constant false)) 3 1 3 rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w145l old_w145l ⟨5, by decide⟩ from learned_2_general _ _ 5 3 rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w145l {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w145l, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w145l, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w145l, right, roots, el, er⟩ ⟨old_w145l, right, roots, el, er⟩ sim_w145l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w146 : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.disj (.read 0) (.neg (.read 0)))) 4)
  | ⟨1, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.disj (.read 0) (.neg (.read 0))) 4 0)
  | ⟨2, _⟩ => (.write 0 (.conj (.constant false) (.neg (.read 0))) 2)
  | ⟨3, _⟩ => (.write 0 (.constant false) 3)
  | ⟨4, _⟩ => (.atomicTestWrite (.read 0) 0 (.conj (.constant false) (.neg (.read 0))) 2 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w146 : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.disj (.read 0) (.neg (.read 0))) 4)
  | ⟨1, _⟩ => (.branch (.neg (.read 0)) 0 0)
  | ⟨2, _⟩ => (.write 0 (.conj (.constant false) (.neg (.read 0))) 2)
  | ⟨3, _⟩ => (.write 0 (.constant false) 3)
  | ⟨4, _⟩ => (.branch (.read 0) 2 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def part_w146 : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.disj (.read 0) (.neg (.read 0)))) 4)
  | ⟨1, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.disj (.read 0) (.neg (.read 0))) 4 0)
  | ⟨2, _⟩ => (.write 0 (.conj (.constant false) (.neg (.read 0))) 2)
  | ⟨3, _⟩ => (.write 0 (.constant false) 3)
  | ⟨4, _⟩ => (.atomicTestWrite (.read 0) 0 (.conj (.constant false) (.neg (.read 0))) 2 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def netN_w146 : Network 1 5 5 := ⟨new_w146, part_w146, [⟨0, 0, 0⟩], true, true⟩
def netO_w146 : Network 1 5 5 := ⟨old_w146, part_w146, [⟨0, 0, 0⟩], true, true⟩
def reachO_w146 : List (Config 1 5 5) := [⟨0, 0, 0⟩, ⟨0, 2, 0⟩, ⟨0, 4, 0⟩, ⟨2, 0, 0⟩, ⟨2, 0, 1⟩, ⟨2, 2, 0⟩, ⟨2, 2, 1⟩, ⟨2, 4, 0⟩, ⟨2, 4, 1⟩, ⟨4, 0, 1⟩, ⟨4, 2, 0⟩, ⟨4, 2, 1⟩, ⟨4, 4, 0⟩, ⟨4, 4, 1⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w146 :
    Reach netN_w146 (⟨4, 0, 0⟩ : Config 1 5 5) ∧
      ¬ Reach netO_w146 (⟨4, 0, 0⟩ : Config 1 5 5) :=
  ⟨reach_of_trace netN_w146 [⟨0, 0, 0⟩, ⟨4, 0, 0⟩] _ (by decide),
   unreach_of_check netO_w146 reachO_w146 _ (by decide)⟩

def new_w148 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.read 0) 1 (.read 0) 0 4)
  | ⟨1, _⟩ => (.branch (.neg (.conj (.read 1) (.read 0))) 7 0)
  | ⟨2, _⟩ => (.branch (.neg (.conj (.read 0) (.read 1))) 0 0)
  | ⟨3, _⟩ => (.write 1 (.read 1) 4)
  | ⟨4, _⟩ => (.branch (.read 0) 4 5)
  | ⟨5, _⟩ => (.write 1 (.read 0) 0)
  | ⟨6, _⟩ => (.write 1 (.neg (.read 1)) 5)
  | ⟨7, _⟩ => (.atomicTestWrite (.disj (.disj (.read 0) (.read 0)) (.neg (.read 1))) 1 (.read 1) 4 3)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w148 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 5 4)
  | ⟨1, _⟩ => (.branch (.neg (.conj (.read 1) (.read 0))) 7 0)
  | ⟨2, _⟩ => (.branch (.neg (.conj (.read 0) (.read 1))) 0 0)
  | ⟨3, _⟩ => (.write 1 (.read 1) 4)
  | ⟨4, _⟩ => (.branch (.read 0) 4 5)
  | ⟨5, _⟩ => (.write 1 (.read 0) 0)
  | ⟨6, _⟩ => (.write 1 (.neg (.read 1)) 5)
  | ⟨7, _⟩ => (.branch (.disj (.disj (.read 0) (.read 0)) (.neg (.read 1))) 3 3)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w148 : LocalSimulation new_w148 old_w148 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w148 old_w148 ⟨0, by decide⟩ from pc_fuse _ _ _ 5 _ _ _ _ _ rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w148 old_w148 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w148 old_w148 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w148 old_w148 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w148 old_w148 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w148 old_w148 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w148 old_w148 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w148 old_w148 ⟨7, by decide⟩ from pc_fuse _ _ _ 3 _ _ _ _ _ rfl rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w148 {r : Nat} (right : Program 2 r) (roots : List (Config 2 8 r)) (el er : Bool)
    {s : Config 2 8 r} (h : Reach (⟨new_w148, right, roots, el, er⟩ : Network 2 8 r) s) :
    Reach (⟨old_w148, right, roots, el, er⟩ : Network 2 8 r) s :=
  reach_refinement ⟨new_w148, right, roots, el, er⟩ ⟨old_w148, right, roots, el, er⟩ sim_w148
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w148l : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.read 0) 1 (.read 0) 0 4)
  | ⟨1, _⟩ => (.branch (.neg (.conj (.read 1) (.read 0))) 7 0)
  | ⟨2, _⟩ => (.branch (.neg (.conj (.read 0) (.read 1))) 0 0)
  | ⟨3, _⟩ => (.write 1 (.read 1) 4)
  | ⟨4, _⟩ => (.branch (.read 0) 4 5)
  | ⟨5, _⟩ => (.write 1 (.read 0) 0)
  | ⟨6, _⟩ => (.write 1 (.neg (.read 1)) 5)
  | ⟨7, _⟩ => (.atomicTestWrite (.disj (.disj (.read 0) (.read 0)) (.neg (.read 1))) 1 (.read 1) 4 3)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w148l : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 5 4)
  | ⟨1, _⟩ => (.branch (.neg (.conj (.read 1) (.read 0))) 7 0)
  | ⟨2, _⟩ => (.branch (.neg (.conj (.read 0) (.read 1))) 0 0)
  | ⟨3, _⟩ => (.write 1 (.read 1) 4)
  | ⟨4, _⟩ => (.branch (.read 0) 4 5)
  | ⟨5, _⟩ => (.write 1 (.read 0) 0)
  | ⟨6, _⟩ => (.write 1 (.neg (.read 1)) 5)
  | ⟨7, _⟩ => (.branch (.disj (.disj (.read 0) (.read 0)) (.neg (.read 1))) 3 3)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w148l : LocalSimulation new_w148l old_w148l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w148l old_w148l ⟨0, by decide⟩ from learned_3_general _ _ 0 (.read 0) 1 (.read 0) 0 4 5 rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w148l old_w148l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.neg (.conj (.read 1) (.read 0))) 7 0 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w148l old_w148l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.neg (.conj (.read 0) (.read 1))) 0 0 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w148l old_w148l ⟨3, by decide⟩ from learned_0_general _ _ 3 1 (.read 1) 4 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w148l old_w148l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.read 0) 4 5 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w148l old_w148l ⟨5, by decide⟩ from learned_0_general _ _ 5 1 (.read 0) 0 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w148l old_w148l ⟨6, by decide⟩ from learned_0_general _ _ 6 1 (.neg (.read 1)) 5 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w148l old_w148l ⟨7, by decide⟩ from learned_3_general _ _ 7 (.disj (.disj (.read 0) (.read 0)) (.neg (.read 1))) 1 (.read 1) 4 3 3 rfl rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w148l {r : Nat} (right : Program 2 r) (roots : List (Config 2 8 r)) (el er : Bool)
    {s : Config 2 8 r} (h : Reach (⟨new_w148l, right, roots, el, er⟩ : Network 2 8 r) s) :
    Reach (⟨old_w148l, right, roots, el, er⟩ : Network 2 8 r) s :=
  reach_refinement ⟨new_w148l, right, roots, el, er⟩ ⟨old_w148l, right, roots, el, er⟩ sim_w148l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w151 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 1) 2)
  | ⟨1, _⟩ => (.write 1 (.neg (.read 2)) 6)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 1) 1 (.neg (.read 2)) 6 0)
  | ⟨3, _⟩ => (.branch (.disj (.disj (.read 2) (.constant false)) (.neg (.read 0))) 1 3)
  | ⟨4, _⟩ => (.jump 1)
  | ⟨5, _⟩ => (.branch (.conj (.constant true) (.conj (.read 0) (.read 2))) 2 6)
  | ⟨6, _⟩ => (.branch (.read 1) 4 4)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w151 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 1) 2)
  | ⟨1, _⟩ => (.write 1 (.neg (.read 2)) 6)
  | ⟨2, _⟩ => (.branch (.read 1) 1 0)
  | ⟨3, _⟩ => (.branch (.disj (.disj (.read 2) (.constant false)) (.neg (.read 0))) 1 3)
  | ⟨4, _⟩ => (.jump 1)
  | ⟨5, _⟩ => (.branch (.conj (.constant true) (.conj (.read 0) (.read 2))) 2 6)
  | ⟨6, _⟩ => (.branch (.read 1) 4 4)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w151 : LocalSimulation new_w151 old_w151 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w151 old_w151 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w151 old_w151 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w151 old_w151 ⟨2, by decide⟩ from pc_fuse _ _ _ 1 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w151 old_w151 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w151 old_w151 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w151 old_w151 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w151 old_w151 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w151 {r : Nat} (right : Program 3 r) (roots : List (Config 3 7 r)) (el er : Bool)
    {s : Config 3 7 r} (h : Reach (⟨new_w151, right, roots, el, er⟩ : Network 3 7 r) s) :
    Reach (⟨old_w151, right, roots, el, er⟩ : Network 3 7 r) s :=
  reach_refinement ⟨new_w151, right, roots, el, er⟩ ⟨old_w151, right, roots, el, er⟩ sim_w151
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w151l : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 1) 2)
  | ⟨1, _⟩ => (.write 1 (.neg (.read 2)) 6)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 1) 1 (.neg (.read 2)) 6 0)
  | ⟨3, _⟩ => (.branch (.disj (.disj (.read 2) (.constant false)) (.neg (.read 0))) 1 3)
  | ⟨4, _⟩ => (.jump 1)
  | ⟨5, _⟩ => (.branch (.conj (.constant true) (.conj (.read 0) (.read 2))) 2 6)
  | ⟨6, _⟩ => (.branch (.read 1) 4 4)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w151l : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 1) 2)
  | ⟨1, _⟩ => (.write 1 (.neg (.read 2)) 6)
  | ⟨2, _⟩ => (.branch (.read 1) 1 0)
  | ⟨3, _⟩ => (.branch (.disj (.disj (.read 2) (.constant false)) (.neg (.read 0))) 1 3)
  | ⟨4, _⟩ => (.jump 1)
  | ⟨5, _⟩ => (.branch (.conj (.constant true) (.conj (.read 0) (.read 2))) 2 6)
  | ⟨6, _⟩ => (.branch (.read 1) 4 4)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w151l : LocalSimulation new_w151l old_w151l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w151l old_w151l ⟨0, by decide⟩ from learned_0_general _ _ 0 1 (.read 1) 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w151l old_w151l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.neg (.read 2)) 6 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w151l old_w151l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.read 1) 1 (.neg (.read 2)) 6 0 1 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w151l old_w151l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.disj (.disj (.read 2) (.constant false)) (.neg (.read 0))) 1 3 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w151l old_w151l ⟨4, by decide⟩ from learned_2_general _ _ 4 1 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w151l old_w151l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.conj (.constant true) (.conj (.read 0) (.read 2))) 2 6 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w151l old_w151l ⟨6, by decide⟩ from learned_1_general _ _ 6 (.read 1) 4 4 rfl rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w151l {r : Nat} (right : Program 3 r) (roots : List (Config 3 7 r)) (el er : Bool)
    {s : Config 3 7 r} (h : Reach (⟨new_w151l, right, roots, el, er⟩ : Network 3 7 r) s) :
    Reach (⟨old_w151l, right, roots, el, er⟩ : Network 3 7 r) s :=
  reach_refinement ⟨new_w151l, right, roots, el, er⟩ ⟨old_w151l, right, roots, el, er⟩ sim_w151l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w152 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.conj (.disj (.constant false) (.read 2)) (.read 2)) 3)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.branch (.neg (.read 0)) 0 2)
  | ⟨3, _⟩ => (.atomicTestWrite (.disj (.read 2) (.read 2)) 2 (.conj (.disj (.constant false) (.read 2)) (.read 2)) 3 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w152 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.conj (.disj (.constant false) (.read 2)) (.read 2)) 3)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.branch (.neg (.read 0)) 0 2)
  | ⟨3, _⟩ => (.branch (.disj (.read 2) (.read 2)) 0 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w152 : LocalSimulation new_w152 old_w152 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w152 old_w152 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w152 old_w152 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w152 old_w152 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w152 old_w152 ⟨3, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w152 {r : Nat} (right : Program 3 r) (roots : List (Config 3 4 r)) (el er : Bool)
    {s : Config 3 4 r} (h : Reach (⟨new_w152, right, roots, el, er⟩ : Network 3 4 r) s) :
    Reach (⟨old_w152, right, roots, el, er⟩ : Network 3 4 r) s :=
  reach_refinement ⟨new_w152, right, roots, el, er⟩ ⟨old_w152, right, roots, el, er⟩ sim_w152
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w152l : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.conj (.disj (.constant false) (.read 2)) (.read 2)) 3)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.branch (.neg (.read 0)) 0 2)
  | ⟨3, _⟩ => (.atomicTestWrite (.disj (.read 2) (.read 2)) 2 (.conj (.disj (.constant false) (.read 2)) (.read 2)) 3 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w152l : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.conj (.disj (.constant false) (.read 2)) (.read 2)) 3)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.branch (.neg (.read 0)) 0 2)
  | ⟨3, _⟩ => (.branch (.disj (.read 2) (.read 2)) 0 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w152l : LocalSimulation new_w152l old_w152l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w152l old_w152l ⟨0, by decide⟩ from learned_0_general _ _ 0 2 (.conj (.disj (.constant false) (.read 2)) (.read 2)) 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w152l old_w152l ⟨1, by decide⟩ from learned_2_general _ _ 1 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w152l old_w152l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.neg (.read 0)) 0 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w152l old_w152l ⟨3, by decide⟩ from learned_3_general _ _ 3 (.disj (.read 2) (.read 2)) 2 (.conj (.disj (.constant false) (.read 2)) (.read 2)) 3 3 0 rfl rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w152l {r : Nat} (right : Program 3 r) (roots : List (Config 3 4 r)) (el er : Bool)
    {s : Config 3 4 r} (h : Reach (⟨new_w152l, right, roots, el, er⟩ : Network 3 4 r) s) :
    Reach (⟨old_w152l, right, roots, el, er⟩ : Network 3 4 r) s :=
  reach_refinement ⟨new_w152l, right, roots, el, er⟩ ⟨old_w152l, right, roots, el, er⟩ sim_w152l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w153 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 0 1)
  | ⟨1, _⟩ => (.write 1 (.constant true) 0)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w153 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 0 1)
  | ⟨1, _⟩ => (.write 1 (.constant true) 0)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w153 : LocalSimulation new_w153 old_w153 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w153 old_w153 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w153 old_w153 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w153 old_w153 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w153 {r : Nat} (right : Program 3 r) (roots : List (Config 3 3 r)) (el er : Bool)
    {s : Config 3 3 r} (h : Reach (⟨new_w153, right, roots, el, er⟩ : Network 3 3 r) s) :
    Reach (⟨old_w153, right, roots, el, er⟩ : Network 3 3 r) s :=
  reach_refinement ⟨new_w153, right, roots, el, er⟩ ⟨old_w153, right, roots, el, er⟩ sim_w153
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w153l : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 0 1)
  | ⟨1, _⟩ => (.write 1 (.constant true) 0)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w153l : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 0 1)
  | ⟨1, _⟩ => (.write 1 (.constant true) 0)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w153l : LocalSimulation new_w153l old_w153l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w153l old_w153l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.read 0) 0 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w153l old_w153l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.constant true) 0 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w153l old_w153l ⟨2, by decide⟩ from learned_2_general _ _ 2 2 rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w153l {r : Nat} (right : Program 3 r) (roots : List (Config 3 3 r)) (el er : Bool)
    {s : Config 3 3 r} (h : Reach (⟨new_w153l, right, roots, el, er⟩ : Network 3 3 r) s) :
    Reach (⟨old_w153l, right, roots, el, er⟩ : Network 3 3 r) s :=
  reach_refinement ⟨new_w153l, right, roots, el, er⟩ ⟨old_w153l, right, roots, el, er⟩ sim_w153l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w158 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.read 1) (.conj (.read 0) (.read 0))) 5 2)
  | ⟨1, _⟩ => (.write 0 (.conj (.conj (.read 1) (.read 1)) (.read 0)) 5)
  | ⟨2, _⟩ => (.write 1 (.neg (.read 1)) 2)
  | ⟨3, _⟩ => (.write 0 (.disj (.neg (.read 0)) (.disj (.read 1) (.read 1))) 6)
  | ⟨4, _⟩ => (.branch (.conj (.disj (.read 1) (.read 0)) (.constant true)) 2 6)
  | ⟨5, _⟩ => (.write 1 (.disj (.read 0) (.conj (.read 1) (.read 1))) 3)
  | ⟨6, _⟩ => (.atomicTestWrite (.disj (.read 1) (.read 1)) 1 (.disj (.read 0) (.conj (.read 1) (.read 1))) 3 5)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w158 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.read 1) (.conj (.read 0) (.read 0))) 5 2)
  | ⟨1, _⟩ => (.write 0 (.conj (.conj (.read 1) (.read 1)) (.read 0)) 5)
  | ⟨2, _⟩ => (.write 1 (.neg (.read 1)) 2)
  | ⟨3, _⟩ => (.write 0 (.disj (.neg (.read 0)) (.disj (.read 1) (.read 1))) 6)
  | ⟨4, _⟩ => (.branch (.conj (.disj (.read 1) (.read 0)) (.constant true)) 2 6)
  | ⟨5, _⟩ => (.write 1 (.disj (.read 0) (.conj (.read 1) (.read 1))) 3)
  | ⟨6, _⟩ => (.branch (.disj (.read 1) (.read 1)) 5 5)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w158 : LocalSimulation new_w158 old_w158 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w158 old_w158 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w158 old_w158 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w158 old_w158 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w158 old_w158 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w158 old_w158 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w158 old_w158 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w158 old_w158 ⟨6, by decide⟩ from pc_fuse _ _ _ 5 _ _ _ _ _ rfl rfl rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w158 {r : Nat} (right : Program 2 r) (roots : List (Config 2 7 r)) (el er : Bool)
    {s : Config 2 7 r} (h : Reach (⟨new_w158, right, roots, el, er⟩ : Network 2 7 r) s) :
    Reach (⟨old_w158, right, roots, el, er⟩ : Network 2 7 r) s :=
  reach_refinement ⟨new_w158, right, roots, el, er⟩ ⟨old_w158, right, roots, el, er⟩ sim_w158
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w158l : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.read 1) (.conj (.read 0) (.read 0))) 5 2)
  | ⟨1, _⟩ => (.write 0 (.conj (.conj (.read 1) (.read 1)) (.read 0)) 5)
  | ⟨2, _⟩ => (.write 1 (.neg (.read 1)) 2)
  | ⟨3, _⟩ => (.write 0 (.disj (.neg (.read 0)) (.disj (.read 1) (.read 1))) 6)
  | ⟨4, _⟩ => (.branch (.conj (.disj (.read 1) (.read 0)) (.constant true)) 2 6)
  | ⟨5, _⟩ => (.write 1 (.disj (.read 0) (.conj (.read 1) (.read 1))) 3)
  | ⟨6, _⟩ => (.atomicTestWrite (.disj (.read 1) (.read 1)) 1 (.disj (.read 0) (.conj (.read 1) (.read 1))) 3 5)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w158l : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.read 1) (.conj (.read 0) (.read 0))) 5 2)
  | ⟨1, _⟩ => (.write 0 (.conj (.conj (.read 1) (.read 1)) (.read 0)) 5)
  | ⟨2, _⟩ => (.write 1 (.neg (.read 1)) 2)
  | ⟨3, _⟩ => (.write 0 (.disj (.neg (.read 0)) (.disj (.read 1) (.read 1))) 6)
  | ⟨4, _⟩ => (.branch (.conj (.disj (.read 1) (.read 0)) (.constant true)) 2 6)
  | ⟨5, _⟩ => (.write 1 (.disj (.read 0) (.conj (.read 1) (.read 1))) 3)
  | ⟨6, _⟩ => (.branch (.disj (.read 1) (.read 1)) 5 5)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w158l : LocalSimulation new_w158l old_w158l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w158l old_w158l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.conj (.read 1) (.conj (.read 0) (.read 0))) 5 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w158l old_w158l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.conj (.conj (.read 1) (.read 1)) (.read 0)) 5 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w158l old_w158l ⟨2, by decide⟩ from learned_0_general _ _ 2 1 (.neg (.read 1)) 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w158l old_w158l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.disj (.neg (.read 0)) (.disj (.read 1) (.read 1))) 6 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w158l old_w158l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.conj (.disj (.read 1) (.read 0)) (.constant true)) 2 6 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w158l old_w158l ⟨5, by decide⟩ from learned_0_general _ _ 5 1 (.disj (.read 0) (.conj (.read 1) (.read 1))) 3 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w158l old_w158l ⟨6, by decide⟩ from learned_3_general _ _ 6 (.disj (.read 1) (.read 1)) 1 (.disj (.read 0) (.conj (.read 1) (.read 1))) 3 5 5 rfl rfl rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w158l {r : Nat} (right : Program 2 r) (roots : List (Config 2 7 r)) (el er : Bool)
    {s : Config 2 7 r} (h : Reach (⟨new_w158l, right, roots, el, er⟩ : Network 2 7 r) s) :
    Reach (⟨old_w158l, right, roots, el, er⟩ : Network 2 7 r) s :=
  reach_refinement ⟨new_w158l, right, roots, el, er⟩ ⟨old_w158l, right, roots, el, er⟩ sim_w158l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w159 : Program 3 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 1)) 4 0)
  | ⟨1, _⟩ => (.jump 0)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 0) 1 (.constant true) 3 3)
  | ⟨3, _⟩ => (.write 1 (.constant true) 3)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w159 : Program 3 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 1)) 4 0)
  | ⟨1, _⟩ => (.jump 0)
  | ⟨2, _⟩ => (.branch (.read 0) 3 3)
  | ⟨3, _⟩ => (.write 1 (.constant true) 3)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w159 : LocalSimulation new_w159 old_w159 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w159 old_w159 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w159 old_w159 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w159 old_w159 ⟨2, by decide⟩ from pc_fuse _ _ _ 3 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w159 old_w159 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w159 old_w159 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w159 {r : Nat} (right : Program 3 r) (roots : List (Config 3 5 r)) (el er : Bool)
    {s : Config 3 5 r} (h : Reach (⟨new_w159, right, roots, el, er⟩ : Network 3 5 r) s) :
    Reach (⟨old_w159, right, roots, el, er⟩ : Network 3 5 r) s :=
  reach_refinement ⟨new_w159, right, roots, el, er⟩ ⟨old_w159, right, roots, el, er⟩ sim_w159
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w159l : Program 3 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 1)) 4 0)
  | ⟨1, _⟩ => (.jump 0)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 0) 1 (.constant true) 3 3)
  | ⟨3, _⟩ => (.write 1 (.constant true) 3)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w159l : Program 3 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 1)) 4 0)
  | ⟨1, _⟩ => (.jump 0)
  | ⟨2, _⟩ => (.branch (.read 0) 3 3)
  | ⟨3, _⟩ => (.write 1 (.constant true) 3)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w159l : LocalSimulation new_w159l old_w159l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w159l old_w159l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.neg (.read 1)) 4 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w159l old_w159l ⟨1, by decide⟩ from learned_2_general _ _ 1 0 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w159l old_w159l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.read 0) 1 (.constant true) 3 3 3 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w159l old_w159l ⟨3, by decide⟩ from learned_0_general _ _ 3 1 (.constant true) 3 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w159l old_w159l ⟨4, by decide⟩ from learned_2_general _ _ 4 2 rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w159l {r : Nat} (right : Program 3 r) (roots : List (Config 3 5 r)) (el er : Bool)
    {s : Config 3 5 r} (h : Reach (⟨new_w159l, right, roots, el, er⟩ : Network 3 5 r) s) :
    Reach (⟨old_w159l, right, roots, el, er⟩ : Network 3 5 r) s :=
  reach_refinement ⟨new_w159l, right, roots, el, er⟩ ⟨old_w159l, right, roots, el, er⟩ sim_w159l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w161 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 2 1)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.branch (.conj (.disj (.read 0) (.read 1)) (.conj (.constant true) (.constant true))) 2 3)
  | ⟨3, _⟩ => (.write 1 (.disj (.read 1) (.conj (.read 0) (.read 0))) 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w161 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 2 1)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.branch (.conj (.disj (.read 0) (.read 1)) (.conj (.constant true) (.constant true))) 2 3)
  | ⟨3, _⟩ => (.write 1 (.disj (.read 1) (.conj (.read 0) (.read 0))) 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w161 : LocalSimulation new_w161 old_w161 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w161 old_w161 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w161 old_w161 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w161 old_w161 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w161 old_w161 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w161 {r : Nat} (right : Program 3 r) (roots : List (Config 3 4 r)) (el er : Bool)
    {s : Config 3 4 r} (h : Reach (⟨new_w161, right, roots, el, er⟩ : Network 3 4 r) s) :
    Reach (⟨old_w161, right, roots, el, er⟩ : Network 3 4 r) s :=
  reach_refinement ⟨new_w161, right, roots, el, er⟩ ⟨old_w161, right, roots, el, er⟩ sim_w161
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w161l : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 2 1)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.branch (.conj (.disj (.read 0) (.read 1)) (.conj (.constant true) (.constant true))) 2 3)
  | ⟨3, _⟩ => (.write 1 (.disj (.read 1) (.conj (.read 0) (.read 0))) 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w161l : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 2 1)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.branch (.conj (.disj (.read 0) (.read 1)) (.conj (.constant true) (.constant true))) 2 3)
  | ⟨3, _⟩ => (.write 1 (.disj (.read 1) (.conj (.read 0) (.read 0))) 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w161l : LocalSimulation new_w161l old_w161l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w161l old_w161l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.read 1) 2 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w161l old_w161l ⟨1, by decide⟩ from learned_2_general _ _ 1 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w161l old_w161l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.conj (.disj (.read 0) (.read 1)) (.conj (.constant true) (.constant true))) 2 3 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w161l old_w161l ⟨3, by decide⟩ from learned_0_general _ _ 3 1 (.disj (.read 1) (.conj (.read 0) (.read 0))) 1 rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w161l {r : Nat} (right : Program 3 r) (roots : List (Config 3 4 r)) (el er : Bool)
    {s : Config 3 4 r} (h : Reach (⟨new_w161l, right, roots, el, er⟩ : Network 3 4 r) s) :
    Reach (⟨old_w161l, right, roots, el, er⟩ : Network 3 4 r) s :=
  reach_refinement ⟨new_w161l, right, roots, el, er⟩ ⟨old_w161l, right, roots, el, er⟩ sim_w161l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w162 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.read 0) (.disj (.read 0) (.read 1))) 0 1)
  | ⟨1, _⟩ => (.write 0 (.disj (.read 0) (.disj (.read 0) (.read 0))) 3)
  | ⟨2, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.disj (.read 0) (.disj (.read 0) (.read 0))) 3 1)
  | ⟨3, _⟩ => (.branch (.constant false) 0 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w162 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.read 0) (.disj (.read 0) (.read 1))) 0 1)
  | ⟨1, _⟩ => (.write 0 (.disj (.read 0) (.disj (.read 0) (.read 0))) 3)
  | ⟨2, _⟩ => (.branch (.neg (.read 0)) 1 1)
  | ⟨3, _⟩ => (.branch (.constant false) 0 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w162 : LocalSimulation new_w162 old_w162 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w162 old_w162 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w162 old_w162 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w162 old_w162 ⟨2, by decide⟩ from pc_fuse _ _ _ 1 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w162 old_w162 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w162 {r : Nat} (right : Program 2 r) (roots : List (Config 2 4 r)) (el er : Bool)
    {s : Config 2 4 r} (h : Reach (⟨new_w162, right, roots, el, er⟩ : Network 2 4 r) s) :
    Reach (⟨old_w162, right, roots, el, er⟩ : Network 2 4 r) s :=
  reach_refinement ⟨new_w162, right, roots, el, er⟩ ⟨old_w162, right, roots, el, er⟩ sim_w162
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w162l : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.read 0) (.disj (.read 0) (.read 1))) 0 1)
  | ⟨1, _⟩ => (.write 0 (.disj (.read 0) (.disj (.read 0) (.read 0))) 3)
  | ⟨2, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.disj (.read 0) (.disj (.read 0) (.read 0))) 3 1)
  | ⟨3, _⟩ => (.branch (.constant false) 0 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w162l : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.read 0) (.disj (.read 0) (.read 1))) 0 1)
  | ⟨1, _⟩ => (.write 0 (.disj (.read 0) (.disj (.read 0) (.read 0))) 3)
  | ⟨2, _⟩ => (.branch (.neg (.read 0)) 1 1)
  | ⟨3, _⟩ => (.branch (.constant false) 0 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w162l : LocalSimulation new_w162l old_w162l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w162l old_w162l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.disj (.read 0) (.disj (.read 0) (.read 1))) 0 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w162l old_w162l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.disj (.read 0) (.disj (.read 0) (.read 0))) 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w162l old_w162l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.neg (.read 0)) 0 (.disj (.read 0) (.disj (.read 0) (.read 0))) 3 1 1 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w162l old_w162l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.constant false) 0 1 rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w162l {r : Nat} (right : Program 2 r) (roots : List (Config 2 4 r)) (el er : Bool)
    {s : Config 2 4 r} (h : Reach (⟨new_w162l, right, roots, el, er⟩ : Network 2 4 r) s) :
    Reach (⟨old_w162l, right, roots, el, er⟩ : Network 2 4 r) s :=
  reach_refinement ⟨new_w162l, right, roots, el, er⟩ ⟨old_w162l, right, roots, el, er⟩ sim_w162l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w164 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.neg (.read 0))) 0)
  | ⟨1, _⟩ => (.atomicTestWrite (.conj (.constant true) (.disj (.read 0) (.read 0))) 0 (.conj (.neg (.read 0)) (.read 0)) 2 1)
  | ⟨2, _⟩ => (.write 0 (.conj (.neg (.read 0)) (.read 0)) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w164 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.neg (.read 0))) 0)
  | ⟨1, _⟩ => (.branch (.conj (.constant true) (.disj (.read 0) (.read 0))) 2 1)
  | ⟨2, _⟩ => (.write 0 (.conj (.neg (.read 0)) (.read 0)) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w164 : LocalSimulation new_w164 old_w164 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w164 old_w164 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w164 old_w164 ⟨1, by decide⟩ from pc_fuse _ _ _ 2 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w164 old_w164 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w164 {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w164, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w164, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w164, right, roots, el, er⟩ ⟨old_w164, right, roots, el, er⟩ sim_w164
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w164l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.neg (.read 0))) 0)
  | ⟨1, _⟩ => (.atomicTestWrite (.conj (.constant true) (.disj (.read 0) (.read 0))) 0 (.conj (.neg (.read 0)) (.read 0)) 2 1)
  | ⟨2, _⟩ => (.write 0 (.conj (.neg (.read 0)) (.read 0)) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w164l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.neg (.read 0))) 0)
  | ⟨1, _⟩ => (.branch (.conj (.constant true) (.disj (.read 0) (.read 0))) 2 1)
  | ⟨2, _⟩ => (.write 0 (.conj (.neg (.read 0)) (.read 0)) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w164l : LocalSimulation new_w164l old_w164l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w164l old_w164l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.neg (.neg (.read 0))) 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w164l old_w164l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.conj (.constant true) (.disj (.read 0) (.read 0))) 0 (.conj (.neg (.read 0)) (.read 0)) 2 1 2 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w164l old_w164l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.conj (.neg (.read 0)) (.read 0)) 2 rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w164l {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w164l, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w164l, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w164l, right, roots, el, er⟩ ⟨old_w164l, right, roots, el, er⟩ sim_w164l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w167 : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.constant true) 0)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 0) 0 (.constant false) 2 4)
  | ⟨2, _⟩ => (.write 0 (.read 0) 0)
  | ⟨3, _⟩ => (.write 0 (.constant false) 2)
  | ⟨4, _⟩ => .halt
  | ⟨5, _⟩ => (.write 0 (.read 0) 3)
  | ⟨6, _⟩ => (.atomicTestWrite (.disj (.constant false) (.neg (.read 0))) 0 (.read 0) 0 5)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w167 : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 3 6)
  | ⟨1, _⟩ => (.branch (.read 0) 3 4)
  | ⟨2, _⟩ => (.write 0 (.read 0) 0)
  | ⟨3, _⟩ => (.write 0 (.constant false) 2)
  | ⟨4, _⟩ => .halt
  | ⟨5, _⟩ => (.write 0 (.read 0) 3)
  | ⟨6, _⟩ => (.branch (.disj (.constant false) (.neg (.read 0))) 2 5)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def part_w167 : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 3 6)
  | ⟨1, _⟩ => (.branch (.read 0) 3 4)
  | ⟨2, _⟩ => (.write 0 (.read 0) 0)
  | ⟨3, _⟩ => (.write 0 (.constant false) 2)
  | ⟨4, _⟩ => .halt
  | ⟨5, _⟩ => (.write 0 (.read 0) 3)
  | ⟨6, _⟩ => (.branch (.disj (.constant false) (.neg (.read 0))) 2 5)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def netN_w167 : Network 1 7 7 := ⟨new_w167, part_w167, [⟨0, 0, 0⟩], true, true⟩
def netO_w167 : Network 1 7 7 := ⟨old_w167, part_w167, [⟨0, 0, 0⟩], true, true⟩
def reachO_w167 : List (Config 1 7 7) := [⟨0, 0, 0⟩, ⟨0, 2, 0⟩, ⟨0, 6, 0⟩, ⟨2, 0, 0⟩, ⟨2, 2, 0⟩, ⟨2, 6, 0⟩, ⟨6, 0, 0⟩, ⟨6, 2, 0⟩, ⟨6, 6, 0⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w167 :
    Reach netN_w167 (⟨0, 0, 1⟩ : Config 1 7 7) ∧
      ¬ Reach netO_w167 (⟨0, 0, 1⟩ : Config 1 7 7) :=
  ⟨reach_of_trace netN_w167 [⟨0, 0, 0⟩, ⟨0, 0, 1⟩] _ (by decide),
   unreach_of_check netO_w167 reachO_w167 _ (by decide)⟩

def new_w168 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant false) 1 1)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w168 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant false) 1 1)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w168 : LocalSimulation new_w168 old_w168 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w168 old_w168 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w168 old_w168 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w168 old_w168 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w168 {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w168, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w168, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w168, right, roots, el, er⟩ ⟨old_w168, right, roots, el, er⟩ sim_w168
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w168l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant false) 1 1)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w168l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant false) 1 1)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w168l : LocalSimulation new_w168l old_w168l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w168l old_w168l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.constant false) 1 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w168l old_w168l ⟨1, by decide⟩ from learned_2_general _ _ 1 2 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w168l old_w168l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.neg (.read 0)) 1 rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w168l {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w168l, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w168l, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w168l, right, roots, el, er⟩ ⟨old_w168l, right, roots, el, er⟩ sim_w168l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w170 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.branch (.read 1) 6 2)
  | ⟨4, _⟩ => (.atomicTestWrite (.read 0) 0 (.read 1) 0 3)
  | ⟨5, _⟩ => (.jump 1)
  | ⟨6, _⟩ => .halt
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w170 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.branch (.read 1) 6 2)
  | ⟨4, _⟩ => (.branch (.read 0) 0 3)
  | ⟨5, _⟩ => (.jump 1)
  | ⟨6, _⟩ => .halt
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w170 : LocalSimulation new_w170 old_w170 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w170 old_w170 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w170 old_w170 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w170 old_w170 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w170 old_w170 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w170 old_w170 ⟨4, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w170 old_w170 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w170 old_w170 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w170 {r : Nat} (right : Program 3 r) (roots : List (Config 3 7 r)) (el er : Bool)
    {s : Config 3 7 r} (h : Reach (⟨new_w170, right, roots, el, er⟩ : Network 3 7 r) s) :
    Reach (⟨old_w170, right, roots, el, er⟩ : Network 3 7 r) s :=
  reach_refinement ⟨new_w170, right, roots, el, er⟩ ⟨old_w170, right, roots, el, er⟩ sim_w170
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w170l : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.branch (.read 1) 6 2)
  | ⟨4, _⟩ => (.atomicTestWrite (.read 0) 0 (.read 1) 0 3)
  | ⟨5, _⟩ => (.jump 1)
  | ⟨6, _⟩ => .halt
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w170l : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.branch (.read 1) 6 2)
  | ⟨4, _⟩ => (.branch (.read 0) 0 3)
  | ⟨5, _⟩ => (.jump 1)
  | ⟨6, _⟩ => .halt
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w170l : LocalSimulation new_w170l old_w170l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w170l old_w170l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 1) 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w170l old_w170l ⟨1, by decide⟩ from learned_4_general _ _ 1 rfl)
    | ⟨2, _⟩ => (show PcSim new_w170l old_w170l ⟨2, by decide⟩ from learned_2_general _ _ 2 0 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w170l old_w170l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.read 1) 6 2 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w170l old_w170l ⟨4, by decide⟩ from learned_3_general _ _ 4 (.read 0) 0 (.read 1) 0 3 0 rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w170l old_w170l ⟨5, by decide⟩ from learned_2_general _ _ 5 1 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w170l old_w170l ⟨6, by decide⟩ from learned_4_general _ _ 6 rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w170l {r : Nat} (right : Program 3 r) (roots : List (Config 3 7 r)) (el er : Bool)
    {s : Config 3 7 r} (h : Reach (⟨new_w170l, right, roots, el, er⟩ : Network 3 7 r) s) :
    Reach (⟨old_w170l, right, roots, el, er⟩ : Network 3 7 r) s :=
  reach_refinement ⟨new_w170l, right, roots, el, er⟩ ⟨old_w170l, right, roots, el, er⟩ sim_w170l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w173 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 5 5)
  | ⟨1, _⟩ => (.jump 1)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 0) (.neg (.constant true))) 1)
  | ⟨3, _⟩ => (.write 0 (.neg (.read 0)) 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 4)
  | ⟨5, _⟩ => (.jump 5)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w173 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 5 5)
  | ⟨1, _⟩ => (.jump 1)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 0) (.neg (.constant true))) 1)
  | ⟨3, _⟩ => (.write 0 (.neg (.read 0)) 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 4)
  | ⟨5, _⟩ => (.jump 5)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w173 : LocalSimulation new_w173 old_w173 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w173 old_w173 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w173 old_w173 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w173 old_w173 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w173 old_w173 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w173 old_w173 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w173 old_w173 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w173 {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w173, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w173, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w173, right, roots, el, er⟩ ⟨old_w173, right, roots, el, er⟩ sim_w173
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w173l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 5 5)
  | ⟨1, _⟩ => (.jump 1)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 0) (.neg (.constant true))) 1)
  | ⟨3, _⟩ => (.write 0 (.neg (.read 0)) 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 4)
  | ⟨5, _⟩ => (.jump 5)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w173l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 5 5)
  | ⟨1, _⟩ => (.jump 1)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 0) (.neg (.constant true))) 1)
  | ⟨3, _⟩ => (.write 0 (.neg (.read 0)) 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 4)
  | ⟨5, _⟩ => (.jump 5)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w173l : LocalSimulation new_w173l old_w173l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w173l old_w173l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.read 0) 5 5 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w173l old_w173l ⟨1, by decide⟩ from learned_2_general _ _ 1 1 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w173l old_w173l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.conj (.read 0) (.neg (.constant true))) 1 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w173l old_w173l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.neg (.read 0)) 0 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w173l old_w173l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.read 0) 4 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w173l old_w173l ⟨5, by decide⟩ from learned_2_general _ _ 5 5 rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w173l {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w173l, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w173l, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w173l, right, roots, el, er⟩ ⟨old_w173l, right, roots, el, er⟩ sim_w173l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w174 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 1 4)
  | ⟨1, _⟩ => (.write 0 (.read 2) 5)
  | ⟨2, _⟩ => (.jump 5)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨4, _⟩ => (.write 0 (.disj (.read 0) (.constant true)) 3)
  | ⟨5, _⟩ => (.branch (.read 2) 1 3)
  | ⟨6, _⟩ => (.jump 5)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w174 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 1 4)
  | ⟨1, _⟩ => (.write 0 (.read 2) 5)
  | ⟨2, _⟩ => (.jump 5)
  | ⟨3, _⟩ => (.jump 0)
  | ⟨4, _⟩ => (.write 0 (.disj (.read 0) (.constant true)) 3)
  | ⟨5, _⟩ => (.branch (.read 2) 1 3)
  | ⟨6, _⟩ => (.jump 2)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def part_w174 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 1 4)
  | ⟨1, _⟩ => (.write 0 (.read 2) 5)
  | ⟨2, _⟩ => (.jump 5)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨4, _⟩ => (.write 0 (.disj (.read 0) (.constant true)) 3)
  | ⟨5, _⟩ => (.branch (.read 2) 1 3)
  | ⟨6, _⟩ => (.jump 5)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def netN_w174 : Network 3 7 7 := ⟨new_w174, part_w174, [⟨0, 0, 0⟩], true, true⟩
def netO_w174 : Network 3 7 7 := ⟨old_w174, part_w174, [⟨0, 0, 0⟩], true, true⟩
def reachO_w174 : List (Config 3 7 7) := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 3, 0⟩, ⟨0, 3, 1⟩, ⟨0, 4, 0⟩, ⟨0, 4, 1⟩, ⟨0, 5, 0⟩, ⟨0, 5, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩, ⟨1, 3, 0⟩, ⟨1, 3, 1⟩, ⟨1, 4, 1⟩, ⟨1, 5, 0⟩, ⟨1, 5, 1⟩, ⟨3, 0, 0⟩, ⟨3, 0, 1⟩, ⟨3, 1, 0⟩, ⟨3, 1, 1⟩, ⟨3, 3, 0⟩, ⟨3, 3, 1⟩, ⟨3, 4, 0⟩, ⟨3, 4, 1⟩, ⟨3, 5, 0⟩, ⟨3, 5, 1⟩, ⟨4, 0, 0⟩, ⟨4, 1, 0⟩, ⟨4, 1, 1⟩, ⟨4, 3, 0⟩, ⟨4, 3, 1⟩, ⟨4, 4, 0⟩, ⟨4, 5, 0⟩, ⟨5, 0, 0⟩, ⟨5, 1, 0⟩, ⟨5, 1, 1⟩, ⟨5, 3, 0⟩, ⟨5, 3, 1⟩, ⟨5, 4, 0⟩, ⟨5, 5, 0⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w174 :
    Reach netN_w174 (⟨1, 0, 0⟩ : Config 3 7 7) ∧
      ¬ Reach netO_w174 (⟨1, 0, 0⟩ : Config 3 7 7) :=
  ⟨reach_of_trace netN_w174 [⟨0, 0, 0⟩, ⟨4, 0, 0⟩, ⟨3, 0, 1⟩, ⟨1, 0, 1⟩, ⟨5, 0, 0⟩, ⟨3, 0, 0⟩, ⟨1, 0, 0⟩] _ (by decide),
   unreach_of_check netO_w174 reachO_w174 _ (by decide)⟩

def new_w180 : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 0)
  | ⟨1, _⟩ => (.write 2 (.disj (.constant false) (.read 0)) 3)
  | ⟨2, _⟩ => (.branch (.disj (.disj (.read 1) (.constant true)) (.conj (.read 0) (.read 1))) 2 0)
  | ⟨3, _⟩ => (.jump 3)
  | ⟨4, _⟩ => (.branch (.neg (.read 1)) 2 5)
  | ⟨5, _⟩ => (.jump 1)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w180 : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant true) 0 0)
  | ⟨1, _⟩ => (.write 2 (.disj (.constant false) (.read 0)) 3)
  | ⟨2, _⟩ => (.branch (.disj (.disj (.read 1) (.constant true)) (.conj (.read 0) (.read 1))) 2 0)
  | ⟨3, _⟩ => (.jump 3)
  | ⟨4, _⟩ => (.branch (.neg (.read 1)) 2 5)
  | ⟨5, _⟩ => (.jump 1)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w180 : LocalSimulation new_w180 old_w180 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w180 old_w180 ⟨0, by decide⟩ from pc_constbranch _ _ _ _ _ rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w180 old_w180 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w180 old_w180 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w180 old_w180 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w180 old_w180 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w180 old_w180 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w180 {r : Nat} (right : Program 3 r) (roots : List (Config 3 6 r)) (el er : Bool)
    {s : Config 3 6 r} (h : Reach (⟨new_w180, right, roots, el, er⟩ : Network 3 6 r) s) :
    Reach (⟨old_w180, right, roots, el, er⟩ : Network 3 6 r) s :=
  reach_refinement ⟨new_w180, right, roots, el, er⟩ ⟨old_w180, right, roots, el, er⟩ sim_w180
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w180l : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 0)
  | ⟨1, _⟩ => (.write 2 (.disj (.constant false) (.read 0)) 3)
  | ⟨2, _⟩ => (.branch (.disj (.disj (.read 1) (.constant true)) (.conj (.read 0) (.read 1))) 2 0)
  | ⟨3, _⟩ => (.jump 3)
  | ⟨4, _⟩ => (.branch (.neg (.read 1)) 2 5)
  | ⟨5, _⟩ => (.jump 1)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w180l : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant true) 0 0)
  | ⟨1, _⟩ => (.write 2 (.disj (.constant false) (.read 0)) 3)
  | ⟨2, _⟩ => (.branch (.disj (.disj (.read 1) (.constant true)) (.conj (.read 0) (.read 1))) 2 0)
  | ⟨3, _⟩ => (.jump 3)
  | ⟨4, _⟩ => (.branch (.neg (.read 1)) 2 5)
  | ⟨5, _⟩ => (.jump 1)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w180l : LocalSimulation new_w180l old_w180l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w180l old_w180l ⟨0, by decide⟩ from learned_5_general _ _ 0 rfl)
    | ⟨1, _⟩ => (show PcSim new_w180l old_w180l ⟨1, by decide⟩ from learned_0_general _ _ 1 2 (.disj (.constant false) (.read 0)) 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w180l old_w180l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.disj (.disj (.read 1) (.constant true)) (.conj (.read 0) (.read 1))) 2 0 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w180l old_w180l ⟨3, by decide⟩ from learned_2_general _ _ 3 3 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w180l old_w180l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.neg (.read 1)) 2 5 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w180l old_w180l ⟨5, by decide⟩ from learned_2_general _ _ 5 1 rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w180l {r : Nat} (right : Program 3 r) (roots : List (Config 3 6 r)) (el er : Bool)
    {s : Config 3 6 r} (h : Reach (⟨new_w180l, right, roots, el, er⟩ : Network 3 6 r) s) :
    Reach (⟨old_w180l, right, roots, el, er⟩ : Network 3 6 r) s :=
  reach_refinement ⟨new_w180l, right, roots, el, er⟩ ⟨old_w180l, right, roots, el, er⟩ sim_w180l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w182 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.neg (.read 1)) (.disj (.read 1) (.read 1))) 0)
  | ⟨1, _⟩ => (.write 1 (.read 0) 2)
  | ⟨2, _⟩ => .halt
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w182 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.neg (.read 1)) (.disj (.read 1) (.read 1))) 0)
  | ⟨1, _⟩ => (.write 1 (.read 0) 2)
  | ⟨2, _⟩ => .halt
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w182 : LocalSimulation new_w182 old_w182 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w182 old_w182 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w182 old_w182 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w182 old_w182 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w182 {r : Nat} (right : Program 2 r) (roots : List (Config 2 3 r)) (el er : Bool)
    {s : Config 2 3 r} (h : Reach (⟨new_w182, right, roots, el, er⟩ : Network 2 3 r) s) :
    Reach (⟨old_w182, right, roots, el, er⟩ : Network 2 3 r) s :=
  reach_refinement ⟨new_w182, right, roots, el, er⟩ ⟨old_w182, right, roots, el, er⟩ sim_w182
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w182l : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.neg (.read 1)) (.disj (.read 1) (.read 1))) 0)
  | ⟨1, _⟩ => (.write 1 (.read 0) 2)
  | ⟨2, _⟩ => .halt
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w182l : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.neg (.read 1)) (.disj (.read 1) (.read 1))) 0)
  | ⟨1, _⟩ => (.write 1 (.read 0) 2)
  | ⟨2, _⟩ => .halt
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w182l : LocalSimulation new_w182l old_w182l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w182l old_w182l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.conj (.neg (.read 1)) (.disj (.read 1) (.read 1))) 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w182l old_w182l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.read 0) 2 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w182l old_w182l ⟨2, by decide⟩ from learned_4_general _ _ 2 rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w182l {r : Nat} (right : Program 2 r) (roots : List (Config 2 3 r)) (el er : Bool)
    {s : Config 2 3 r} (h : Reach (⟨new_w182l, right, roots, el, er⟩ : Network 2 3 r) s) :
    Reach (⟨old_w182l, right, roots, el, er⟩ : Network 2 3 r) s :=
  reach_refinement ⟨new_w182l, right, roots, el, er⟩ ⟨old_w182l, right, roots, el, er⟩ sim_w182l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w183 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 2) 4 5)
  | ⟨1, _⟩ => (.branch (.read 0) 1 0)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 0) 1 (.conj (.read 1) (.neg (.read 0))) 2 3)
  | ⟨3, _⟩ => (.write 1 (.conj (.read 1) (.neg (.read 0))) 2)
  | ⟨4, _⟩ => (.jump 4)
  | ⟨5, _⟩ => (.jump 0)
  | ⟨6, _⟩ => (.branch (.conj (.disj (.read 0) (.read 1)) (.read 1)) 0 6)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w183 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 2) 4 5)
  | ⟨1, _⟩ => (.branch (.read 0) 1 0)
  | ⟨2, _⟩ => (.branch (.read 0) 3 3)
  | ⟨3, _⟩ => (.write 1 (.conj (.read 1) (.neg (.read 0))) 2)
  | ⟨4, _⟩ => (.branch (.constant true) 4 3)
  | ⟨5, _⟩ => (.jump 0)
  | ⟨6, _⟩ => (.branch (.conj (.disj (.read 0) (.read 1)) (.read 1)) 0 6)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w183 : LocalSimulation new_w183 old_w183 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w183 old_w183 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w183 old_w183 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w183 old_w183 ⟨2, by decide⟩ from pc_fuse _ _ _ 3 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w183 old_w183 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w183 old_w183 ⟨4, by decide⟩ from pc_constbranch _ _ _ _ _ rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w183 old_w183 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w183 old_w183 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w183 {r : Nat} (right : Program 3 r) (roots : List (Config 3 7 r)) (el er : Bool)
    {s : Config 3 7 r} (h : Reach (⟨new_w183, right, roots, el, er⟩ : Network 3 7 r) s) :
    Reach (⟨old_w183, right, roots, el, er⟩ : Network 3 7 r) s :=
  reach_refinement ⟨new_w183, right, roots, el, er⟩ ⟨old_w183, right, roots, el, er⟩ sim_w183
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w183l : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 2) 4 5)
  | ⟨1, _⟩ => (.branch (.read 0) 1 0)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 0) 1 (.conj (.read 1) (.neg (.read 0))) 2 3)
  | ⟨3, _⟩ => (.write 1 (.conj (.read 1) (.neg (.read 0))) 2)
  | ⟨4, _⟩ => (.jump 4)
  | ⟨5, _⟩ => (.jump 0)
  | ⟨6, _⟩ => (.branch (.conj (.disj (.read 0) (.read 1)) (.read 1)) 0 6)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w183l : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 2) 4 5)
  | ⟨1, _⟩ => (.branch (.read 0) 1 0)
  | ⟨2, _⟩ => (.branch (.read 0) 3 3)
  | ⟨3, _⟩ => (.write 1 (.conj (.read 1) (.neg (.read 0))) 2)
  | ⟨4, _⟩ => (.branch (.constant true) 4 3)
  | ⟨5, _⟩ => (.jump 0)
  | ⟨6, _⟩ => (.branch (.conj (.disj (.read 0) (.read 1)) (.read 1)) 0 6)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w183l : LocalSimulation new_w183l old_w183l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w183l old_w183l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.read 2) 4 5 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w183l old_w183l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.read 0) 1 0 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w183l old_w183l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.read 0) 1 (.conj (.read 1) (.neg (.read 0))) 2 3 3 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w183l old_w183l ⟨3, by decide⟩ from learned_0_general _ _ 3 1 (.conj (.read 1) (.neg (.read 0))) 2 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w183l old_w183l ⟨4, by decide⟩ from learned_5_general _ _ 4 rfl)
    | ⟨5, _⟩ => (show PcSim new_w183l old_w183l ⟨5, by decide⟩ from learned_2_general _ _ 5 0 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w183l old_w183l ⟨6, by decide⟩ from learned_1_general _ _ 6 (.conj (.disj (.read 0) (.read 1)) (.read 1)) 0 6 rfl rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w183l {r : Nat} (right : Program 3 r) (roots : List (Config 3 7 r)) (el er : Bool)
    {s : Config 3 7 r} (h : Reach (⟨new_w183l, right, roots, el, er⟩ : Network 3 7 r) s) :
    Reach (⟨old_w183l, right, roots, el, er⟩ : Network 3 7 r) s :=
  reach_refinement ⟨new_w183l, right, roots, el, er⟩ ⟨old_w183l, right, roots, el, er⟩ sim_w183l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w189 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 1)
  | ⟨1, _⟩ => (.atomicTestWrite (.conj (.read 1) (.read 1)) 1 (.read 1) 6 2)
  | ⟨2, _⟩ => (.branch (.constant false) 3 2)
  | ⟨3, _⟩ => (.write 1 (.read 0) 5)
  | ⟨4, _⟩ => (.branch (.read 1) 6 0)
  | ⟨5, _⟩ => (.write 0 (.disj (.read 0) (.read 0)) 0)
  | ⟨6, _⟩ => (.write 1 (.constant true) 2)
  | ⟨7, _⟩ => (.write 1 (.read 1) 6)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w189 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 1)
  | ⟨1, _⟩ => (.branch (.conj (.read 1) (.read 1)) 7 2)
  | ⟨2, _⟩ => (.branch (.constant false) 3 2)
  | ⟨3, _⟩ => (.write 1 (.read 0) 5)
  | ⟨4, _⟩ => (.branch (.read 1) 6 0)
  | ⟨5, _⟩ => (.write 0 (.disj (.read 0) (.read 0)) 0)
  | ⟨6, _⟩ => (.write 1 (.constant true) 2)
  | ⟨7, _⟩ => (.write 1 (.read 1) 6)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w189 : LocalSimulation new_w189 old_w189 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w189 old_w189 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w189 old_w189 ⟨1, by decide⟩ from pc_fuse _ _ _ 7 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w189 old_w189 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w189 old_w189 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w189 old_w189 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w189 old_w189 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w189 old_w189 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w189 old_w189 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w189 {r : Nat} (right : Program 2 r) (roots : List (Config 2 8 r)) (el er : Bool)
    {s : Config 2 8 r} (h : Reach (⟨new_w189, right, roots, el, er⟩ : Network 2 8 r) s) :
    Reach (⟨old_w189, right, roots, el, er⟩ : Network 2 8 r) s :=
  reach_refinement ⟨new_w189, right, roots, el, er⟩ ⟨old_w189, right, roots, el, er⟩ sim_w189
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w189l : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 1)
  | ⟨1, _⟩ => (.atomicTestWrite (.conj (.read 1) (.read 1)) 1 (.read 1) 6 2)
  | ⟨2, _⟩ => (.branch (.constant false) 3 2)
  | ⟨3, _⟩ => (.write 1 (.read 0) 5)
  | ⟨4, _⟩ => (.branch (.read 1) 6 0)
  | ⟨5, _⟩ => (.write 0 (.disj (.read 0) (.read 0)) 0)
  | ⟨6, _⟩ => (.write 1 (.constant true) 2)
  | ⟨7, _⟩ => (.write 1 (.read 1) 6)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w189l : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 1)
  | ⟨1, _⟩ => (.branch (.conj (.read 1) (.read 1)) 7 2)
  | ⟨2, _⟩ => (.branch (.constant false) 3 2)
  | ⟨3, _⟩ => (.write 1 (.read 0) 5)
  | ⟨4, _⟩ => (.branch (.read 1) 6 0)
  | ⟨5, _⟩ => (.write 0 (.disj (.read 0) (.read 0)) 0)
  | ⟨6, _⟩ => (.write 1 (.constant true) 2)
  | ⟨7, _⟩ => (.write 1 (.read 1) 6)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w189l : LocalSimulation new_w189l old_w189l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w189l old_w189l ⟨0, by decide⟩ from learned_2_general _ _ 0 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w189l old_w189l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.conj (.read 1) (.read 1)) 1 (.read 1) 6 2 7 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w189l old_w189l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.constant false) 3 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w189l old_w189l ⟨3, by decide⟩ from learned_0_general _ _ 3 1 (.read 0) 5 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w189l old_w189l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.read 1) 6 0 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w189l old_w189l ⟨5, by decide⟩ from learned_0_general _ _ 5 0 (.disj (.read 0) (.read 0)) 0 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w189l old_w189l ⟨6, by decide⟩ from learned_0_general _ _ 6 1 (.constant true) 2 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w189l old_w189l ⟨7, by decide⟩ from learned_0_general _ _ 7 1 (.read 1) 6 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w189l {r : Nat} (right : Program 2 r) (roots : List (Config 2 8 r)) (el er : Bool)
    {s : Config 2 8 r} (h : Reach (⟨new_w189l, right, roots, el, er⟩ : Network 2 8 r) s) :
    Reach (⟨old_w189l, right, roots, el, er⟩ : Network 2 8 r) s :=
  reach_refinement ⟨new_w189l, right, roots, el, er⟩ ⟨old_w189l, right, roots, el, er⟩ sim_w189l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w191 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.read 0)) 2)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.atomicTestWrite (.constant true) 0 (.neg (.read 0)) 2 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w191 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.read 0)) 2)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.branch (.constant true) 0 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w191 : LocalSimulation new_w191 old_w191 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w191 old_w191 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w191 old_w191 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w191 old_w191 ⟨2, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w191 {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w191, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w191, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w191, right, roots, el, er⟩ ⟨old_w191, right, roots, el, er⟩ sim_w191
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w191l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.read 0)) 2)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.atomicTestWrite (.constant true) 0 (.neg (.read 0)) 2 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w191l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.read 0)) 2)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.branch (.constant true) 0 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w191l : LocalSimulation new_w191l old_w191l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w191l old_w191l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.neg (.read 0)) 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w191l old_w191l ⟨1, by decide⟩ from learned_2_general _ _ 1 2 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w191l old_w191l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.constant true) 0 (.neg (.read 0)) 2 1 0 rfl rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w191l {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w191l, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w191l, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w191l, right, roots, el, er⟩ ⟨old_w191l, right, roots, el, er⟩ sim_w191l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w197 : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.read 0) (.read 0)) 1)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.branch (.disj (.read 0) (.disj (.constant false) (.constant false))) 0 1)
  | ⟨3, _⟩ => (.branch (.read 0) 2 2)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w197 : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.read 0) (.read 0)) 1)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.branch (.disj (.read 0) (.disj (.constant false) (.constant false))) 0 1)
  | ⟨3, _⟩ => (.branch (.read 0) 2 2)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w197 : LocalSimulation new_w197 old_w197 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w197 old_w197 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w197 old_w197 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w197 old_w197 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w197 old_w197 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w197 {r : Nat} (right : Program 1 r) (roots : List (Config 1 4 r)) (el er : Bool)
    {s : Config 1 4 r} (h : Reach (⟨new_w197, right, roots, el, er⟩ : Network 1 4 r) s) :
    Reach (⟨old_w197, right, roots, el, er⟩ : Network 1 4 r) s :=
  reach_refinement ⟨new_w197, right, roots, el, er⟩ ⟨old_w197, right, roots, el, er⟩ sim_w197
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w197l : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.read 0) (.read 0)) 1)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.branch (.disj (.read 0) (.disj (.constant false) (.constant false))) 0 1)
  | ⟨3, _⟩ => (.branch (.read 0) 2 2)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w197l : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.read 0) (.read 0)) 1)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.branch (.disj (.read 0) (.disj (.constant false) (.constant false))) 0 1)
  | ⟨3, _⟩ => (.branch (.read 0) 2 2)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w197l : LocalSimulation new_w197l old_w197l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w197l old_w197l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.conj (.read 0) (.read 0)) 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w197l old_w197l ⟨1, by decide⟩ from learned_2_general _ _ 1 2 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w197l old_w197l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.disj (.read 0) (.disj (.constant false) (.constant false))) 0 1 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w197l old_w197l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.read 0) 2 2 rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w197l {r : Nat} (right : Program 1 r) (roots : List (Config 1 4 r)) (el er : Bool)
    {s : Config 1 4 r} (h : Reach (⟨new_w197l, right, roots, el, er⟩ : Network 1 4 r) s) :
    Reach (⟨old_w197l, right, roots, el, er⟩ : Network 1 4 r) s :=
  reach_refinement ⟨new_w197l, right, roots, el, er⟩ ⟨old_w197l, right, roots, el, er⟩ sim_w197l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w200 : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.read 0) (.read 0)) 4 6)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 0) 0 (.read 0) 6 2)
  | ⟨2, _⟩ => (.atomicTestWrite (.disj (.conj (.constant true) (.read 0)) (.read 0)) 0 (.read 0) 6 1)
  | ⟨3, _⟩ => (.write 0 (.read 0) 6)
  | ⟨4, _⟩ => (.jump 5)
  | ⟨5, _⟩ => (.branch (.read 0) 5 0)
  | ⟨6, _⟩ => (.write 0 (.read 0) 6)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w200 : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.read 0) (.read 0)) 4 6)
  | ⟨1, _⟩ => (.branch (.read 0) 3 2)
  | ⟨2, _⟩ => (.branch (.disj (.conj (.constant true) (.read 0)) (.read 0)) 6 1)
  | ⟨3, _⟩ => (.write 0 (.read 0) 6)
  | ⟨4, _⟩ => (.jump 5)
  | ⟨5, _⟩ => (.branch (.read 0) 5 0)
  | ⟨6, _⟩ => (.write 0 (.read 0) 6)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w200 : LocalSimulation new_w200 old_w200 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w200 old_w200 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w200 old_w200 ⟨1, by decide⟩ from pc_fuse _ _ _ 3 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w200 old_w200 ⟨2, by decide⟩ from pc_fuse _ _ _ 6 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w200 old_w200 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w200 old_w200 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w200 old_w200 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w200 old_w200 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w200 {r : Nat} (right : Program 1 r) (roots : List (Config 1 7 r)) (el er : Bool)
    {s : Config 1 7 r} (h : Reach (⟨new_w200, right, roots, el, er⟩ : Network 1 7 r) s) :
    Reach (⟨old_w200, right, roots, el, er⟩ : Network 1 7 r) s :=
  reach_refinement ⟨new_w200, right, roots, el, er⟩ ⟨old_w200, right, roots, el, er⟩ sim_w200
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w200l : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.read 0) (.read 0)) 4 6)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 0) 0 (.read 0) 6 2)
  | ⟨2, _⟩ => (.atomicTestWrite (.disj (.conj (.constant true) (.read 0)) (.read 0)) 0 (.read 0) 6 1)
  | ⟨3, _⟩ => (.write 0 (.read 0) 6)
  | ⟨4, _⟩ => (.jump 5)
  | ⟨5, _⟩ => (.branch (.read 0) 5 0)
  | ⟨6, _⟩ => (.write 0 (.read 0) 6)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w200l : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.read 0) (.read 0)) 4 6)
  | ⟨1, _⟩ => (.branch (.read 0) 3 2)
  | ⟨2, _⟩ => (.branch (.disj (.conj (.constant true) (.read 0)) (.read 0)) 6 1)
  | ⟨3, _⟩ => (.write 0 (.read 0) 6)
  | ⟨4, _⟩ => (.jump 5)
  | ⟨5, _⟩ => (.branch (.read 0) 5 0)
  | ⟨6, _⟩ => (.write 0 (.read 0) 6)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w200l : LocalSimulation new_w200l old_w200l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w200l old_w200l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.disj (.read 0) (.read 0)) 4 6 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w200l old_w200l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.read 0) 0 (.read 0) 6 2 3 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w200l old_w200l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.disj (.conj (.constant true) (.read 0)) (.read 0)) 0 (.read 0) 6 1 6 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w200l old_w200l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.read 0) 6 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w200l old_w200l ⟨4, by decide⟩ from learned_2_general _ _ 4 5 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w200l old_w200l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.read 0) 5 0 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w200l old_w200l ⟨6, by decide⟩ from learned_0_general _ _ 6 0 (.read 0) 6 rfl rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w200l {r : Nat} (right : Program 1 r) (roots : List (Config 1 7 r)) (el er : Bool)
    {s : Config 1 7 r} (h : Reach (⟨new_w200l, right, roots, el, er⟩ : Network 1 7 r) s) :
    Reach (⟨old_w200l, right, roots, el, er⟩ : Network 1 7 r) s :=
  reach_refinement ⟨new_w200l, right, roots, el, er⟩ ⟨old_w200l, right, roots, el, er⟩ sim_w200l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w202 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 2)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.write 0 (.conj (.conj (.read 1) (.constant true)) (.constant true)) 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w202 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 2)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.write 0 (.conj (.conj (.read 1) (.constant true)) (.constant true)) 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w202 : LocalSimulation new_w202 old_w202 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w202 old_w202 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w202 old_w202 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w202 old_w202 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w202 {r : Nat} (right : Program 2 r) (roots : List (Config 2 3 r)) (el er : Bool)
    {s : Config 2 3 r} (h : Reach (⟨new_w202, right, roots, el, er⟩ : Network 2 3 r) s) :
    Reach (⟨old_w202, right, roots, el, er⟩ : Network 2 3 r) s :=
  reach_refinement ⟨new_w202, right, roots, el, er⟩ ⟨old_w202, right, roots, el, er⟩ sim_w202
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w202l : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 2)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.write 0 (.conj (.conj (.read 1) (.constant true)) (.constant true)) 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w202l : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 2)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.write 0 (.conj (.conj (.read 1) (.constant true)) (.constant true)) 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w202l : LocalSimulation new_w202l old_w202l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w202l old_w202l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 1) 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w202l old_w202l ⟨1, by decide⟩ from learned_2_general _ _ 1 2 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w202l old_w202l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.conj (.conj (.read 1) (.constant true)) (.constant true)) 0 rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w202l {r : Nat} (right : Program 2 r) (roots : List (Config 2 3 r)) (el er : Bool)
    {s : Config 2 3 r} (h : Reach (⟨new_w202l, right, roots, el, er⟩ : Network 2 3 r) s) :
    Reach (⟨old_w202l, right, roots, el, er⟩ : Network 2 3 r) s :=
  reach_refinement ⟨new_w202l, right, roots, el, er⟩ ⟨old_w202l, right, roots, el, er⟩ sim_w202l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w206 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.branch (.read 0) 2 3)
  | ⟨2, _⟩ => (.write 1 (.neg (.read 0)) 2)
  | ⟨3, _⟩ => (.jump 0)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w206 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.branch (.read 0) 2 3)
  | ⟨2, _⟩ => (.write 1 (.neg (.read 0)) 2)
  | ⟨3, _⟩ => (.jump 0)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w206 : LocalSimulation new_w206 old_w206 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w206 old_w206 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w206 old_w206 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w206 old_w206 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w206 old_w206 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w206 {r : Nat} (right : Program 2 r) (roots : List (Config 2 4 r)) (el er : Bool)
    {s : Config 2 4 r} (h : Reach (⟨new_w206, right, roots, el, er⟩ : Network 2 4 r) s) :
    Reach (⟨old_w206, right, roots, el, er⟩ : Network 2 4 r) s :=
  reach_refinement ⟨new_w206, right, roots, el, er⟩ ⟨old_w206, right, roots, el, er⟩ sim_w206
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w206l : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.branch (.read 0) 2 3)
  | ⟨2, _⟩ => (.write 1 (.neg (.read 0)) 2)
  | ⟨3, _⟩ => (.jump 0)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w206l : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.branch (.read 0) 2 3)
  | ⟨2, _⟩ => (.write 1 (.neg (.read 0)) 2)
  | ⟨3, _⟩ => (.jump 0)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w206l : LocalSimulation new_w206l old_w206l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w206l old_w206l ⟨0, by decide⟩ from learned_4_general _ _ 0 rfl)
    | ⟨1, _⟩ => (show PcSim new_w206l old_w206l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.read 0) 2 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w206l old_w206l ⟨2, by decide⟩ from learned_0_general _ _ 2 1 (.neg (.read 0)) 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w206l old_w206l ⟨3, by decide⟩ from learned_2_general _ _ 3 0 rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w206l {r : Nat} (right : Program 2 r) (roots : List (Config 2 4 r)) (el er : Bool)
    {s : Config 2 4 r} (h : Reach (⟨new_w206l, right, roots, el, er⟩ : Network 2 4 r) s) :
    Reach (⟨old_w206l, right, roots, el, er⟩ : Network 2 4 r) s :=
  reach_refinement ⟨new_w206l, right, roots, el, er⟩ ⟨old_w206l, right, roots, el, er⟩ sim_w206l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w207 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.read 0) 1 (.neg (.read 1)) 4 5)
  | ⟨1, _⟩ => (.write 2 (.neg (.conj (.constant true) (.read 0))) 4)
  | ⟨2, _⟩ => (.atomicTestWrite (.disj (.read 0) (.disj (.constant false) (.read 1))) 2 (.neg (.conj (.constant true) (.read 0))) 4 6)
  | ⟨3, _⟩ => (.write 2 (.read 1) 2)
  | ⟨4, _⟩ => (.write 1 (.neg (.read 1)) 4)
  | ⟨5, _⟩ => (.branch (.conj (.conj (.read 0) (.constant false)) (.read 0)) 2 5)
  | ⟨6, _⟩ => (.write 0 (.read 0) 6)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w207 : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 4 5)
  | ⟨1, _⟩ => (.write 2 (.neg (.conj (.constant true) (.read 0))) 4)
  | ⟨2, _⟩ => (.branch (.disj (.read 0) (.disj (.constant false) (.read 1))) 1 6)
  | ⟨3, _⟩ => (.write 2 (.read 1) 2)
  | ⟨4, _⟩ => (.write 1 (.neg (.read 1)) 4)
  | ⟨5, _⟩ => (.branch (.conj (.conj (.read 0) (.constant false)) (.read 0)) 2 5)
  | ⟨6, _⟩ => (.write 0 (.read 0) 6)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w207 : LocalSimulation new_w207 old_w207 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w207 old_w207 ⟨0, by decide⟩ from pc_fuse _ _ _ 4 _ _ _ _ _ rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w207 old_w207 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w207 old_w207 ⟨2, by decide⟩ from pc_fuse _ _ _ 1 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w207 old_w207 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w207 old_w207 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w207 old_w207 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w207 old_w207 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w207 {r : Nat} (right : Program 3 r) (roots : List (Config 3 7 r)) (el er : Bool)
    {s : Config 3 7 r} (h : Reach (⟨new_w207, right, roots, el, er⟩ : Network 3 7 r) s) :
    Reach (⟨old_w207, right, roots, el, er⟩ : Network 3 7 r) s :=
  reach_refinement ⟨new_w207, right, roots, el, er⟩ ⟨old_w207, right, roots, el, er⟩ sim_w207
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w207l : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.read 0) 1 (.neg (.read 1)) 4 5)
  | ⟨1, _⟩ => (.write 2 (.neg (.conj (.constant true) (.read 0))) 4)
  | ⟨2, _⟩ => (.atomicTestWrite (.disj (.read 0) (.disj (.constant false) (.read 1))) 2 (.neg (.conj (.constant true) (.read 0))) 4 6)
  | ⟨3, _⟩ => (.write 2 (.read 1) 2)
  | ⟨4, _⟩ => (.write 1 (.neg (.read 1)) 4)
  | ⟨5, _⟩ => (.branch (.conj (.conj (.read 0) (.constant false)) (.read 0)) 2 5)
  | ⟨6, _⟩ => (.write 0 (.read 0) 6)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w207l : Program 3 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 4 5)
  | ⟨1, _⟩ => (.write 2 (.neg (.conj (.constant true) (.read 0))) 4)
  | ⟨2, _⟩ => (.branch (.disj (.read 0) (.disj (.constant false) (.read 1))) 1 6)
  | ⟨3, _⟩ => (.write 2 (.read 1) 2)
  | ⟨4, _⟩ => (.write 1 (.neg (.read 1)) 4)
  | ⟨5, _⟩ => (.branch (.conj (.conj (.read 0) (.constant false)) (.read 0)) 2 5)
  | ⟨6, _⟩ => (.write 0 (.read 0) 6)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w207l : LocalSimulation new_w207l old_w207l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w207l old_w207l ⟨0, by decide⟩ from learned_3_general _ _ 0 (.read 0) 1 (.neg (.read 1)) 4 5 4 rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w207l old_w207l ⟨1, by decide⟩ from learned_0_general _ _ 1 2 (.neg (.conj (.constant true) (.read 0))) 4 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w207l old_w207l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.disj (.read 0) (.disj (.constant false) (.read 1))) 2 (.neg (.conj (.constant true) (.read 0))) 4 6 1 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w207l old_w207l ⟨3, by decide⟩ from learned_0_general _ _ 3 2 (.read 1) 2 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w207l old_w207l ⟨4, by decide⟩ from learned_0_general _ _ 4 1 (.neg (.read 1)) 4 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w207l old_w207l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.conj (.conj (.read 0) (.constant false)) (.read 0)) 2 5 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w207l old_w207l ⟨6, by decide⟩ from learned_0_general _ _ 6 0 (.read 0) 6 rfl rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w207l {r : Nat} (right : Program 3 r) (roots : List (Config 3 7 r)) (el er : Bool)
    {s : Config 3 7 r} (h : Reach (⟨new_w207l, right, roots, el, er⟩ : Network 3 7 r) s) :
    Reach (⟨old_w207l, right, roots, el, er⟩ : Network 3 7 r) s :=
  reach_refinement ⟨new_w207l, right, roots, el, er⟩ ⟨old_w207l, right, roots, el, er⟩ sim_w207l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w208 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.read 0) 1)
  | ⟨1, _⟩ => (.write 2 (.read 0) 4)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 1) 2 (.read 0) 4 7)
  | ⟨3, _⟩ => (.branch (.read 2) 6 3)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨5, _⟩ => (.jump 7)
  | ⟨6, _⟩ => (.branch (.constant false) 5 3)
  | ⟨7, _⟩ => (.jump 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w208 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.read 0) 1)
  | ⟨1, _⟩ => (.write 2 (.read 0) 4)
  | ⟨2, _⟩ => (.branch (.read 1) 1 7)
  | ⟨3, _⟩ => (.branch (.read 2) 6 3)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨5, _⟩ => (.jump 7)
  | ⟨6, _⟩ => (.branch (.constant false) 5 3)
  | ⟨7, _⟩ => (.jump 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w208 : LocalSimulation new_w208 old_w208 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w208 old_w208 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w208 old_w208 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w208 old_w208 ⟨2, by decide⟩ from pc_fuse _ _ _ 1 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w208 old_w208 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w208 old_w208 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w208 old_w208 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w208 old_w208 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w208 old_w208 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w208 {r : Nat} (right : Program 3 r) (roots : List (Config 3 8 r)) (el er : Bool)
    {s : Config 3 8 r} (h : Reach (⟨new_w208, right, roots, el, er⟩ : Network 3 8 r) s) :
    Reach (⟨old_w208, right, roots, el, er⟩ : Network 3 8 r) s :=
  reach_refinement ⟨new_w208, right, roots, el, er⟩ ⟨old_w208, right, roots, el, er⟩ sim_w208
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w208l : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.read 0) 1)
  | ⟨1, _⟩ => (.write 2 (.read 0) 4)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 1) 2 (.read 0) 4 7)
  | ⟨3, _⟩ => (.branch (.read 2) 6 3)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨5, _⟩ => (.jump 7)
  | ⟨6, _⟩ => (.branch (.constant false) 5 3)
  | ⟨7, _⟩ => (.jump 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w208l : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.read 0) 1)
  | ⟨1, _⟩ => (.write 2 (.read 0) 4)
  | ⟨2, _⟩ => (.branch (.read 1) 1 7)
  | ⟨3, _⟩ => (.branch (.read 2) 6 3)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨5, _⟩ => (.jump 7)
  | ⟨6, _⟩ => (.branch (.constant false) 5 3)
  | ⟨7, _⟩ => (.jump 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w208l : LocalSimulation new_w208l old_w208l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w208l old_w208l ⟨0, by decide⟩ from learned_0_general _ _ 0 2 (.read 0) 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w208l old_w208l ⟨1, by decide⟩ from learned_0_general _ _ 1 2 (.read 0) 4 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w208l old_w208l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.read 1) 2 (.read 0) 4 7 1 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w208l old_w208l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.read 2) 6 3 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w208l old_w208l ⟨4, by decide⟩ from learned_2_general _ _ 4 2 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w208l old_w208l ⟨5, by decide⟩ from learned_2_general _ _ 5 7 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w208l old_w208l ⟨6, by decide⟩ from learned_1_general _ _ 6 (.constant false) 5 3 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w208l old_w208l ⟨7, by decide⟩ from learned_2_general _ _ 7 2 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w208l {r : Nat} (right : Program 3 r) (roots : List (Config 3 8 r)) (el er : Bool)
    {s : Config 3 8 r} (h : Reach (⟨new_w208l, right, roots, el, er⟩ : Network 3 8 r) s) :
    Reach (⟨old_w208l, right, roots, el, er⟩ : Network 3 8 r) s :=
  reach_refinement ⟨new_w208l, right, roots, el, er⟩ ⟨old_w208l, right, roots, el, er⟩ sim_w208l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w214 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.neg (.neg (.read 1))) 1 (.disj (.read 0) (.neg (.read 1))) 2 0)
  | ⟨1, _⟩ => (.write 1 (.read 0) 4)
  | ⟨2, _⟩ => (.write 1 (.conj (.disj (.read 0) (.constant true)) (.read 0)) 6)
  | ⟨3, _⟩ => (.write 0 (.conj (.neg (.read 1)) (.neg (.read 1))) 4)
  | ⟨4, _⟩ => (.branch (.disj (.conj (.read 0) (.read 1)) (.constant false)) 0 1)
  | ⟨5, _⟩ => (.branch (.read 1) 6 4)
  | ⟨6, _⟩ => (.write 1 (.disj (.read 0) (.neg (.read 1))) 2)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w214 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.neg (.read 1))) 6 0)
  | ⟨1, _⟩ => (.write 1 (.read 0) 4)
  | ⟨2, _⟩ => (.write 1 (.conj (.disj (.read 0) (.constant true)) (.read 0)) 6)
  | ⟨3, _⟩ => (.write 0 (.conj (.neg (.read 1)) (.neg (.read 1))) 4)
  | ⟨4, _⟩ => (.branch (.disj (.conj (.read 0) (.read 1)) (.constant false)) 0 1)
  | ⟨5, _⟩ => (.branch (.read 1) 6 4)
  | ⟨6, _⟩ => (.write 1 (.disj (.read 0) (.neg (.read 1))) 2)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w214 : LocalSimulation new_w214 old_w214 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w214 old_w214 ⟨0, by decide⟩ from pc_fuse _ _ _ 6 _ _ _ _ _ rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w214 old_w214 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w214 old_w214 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w214 old_w214 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w214 old_w214 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w214 old_w214 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w214 old_w214 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w214 {r : Nat} (right : Program 2 r) (roots : List (Config 2 7 r)) (el er : Bool)
    {s : Config 2 7 r} (h : Reach (⟨new_w214, right, roots, el, er⟩ : Network 2 7 r) s) :
    Reach (⟨old_w214, right, roots, el, er⟩ : Network 2 7 r) s :=
  reach_refinement ⟨new_w214, right, roots, el, er⟩ ⟨old_w214, right, roots, el, er⟩ sim_w214
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w214l : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.neg (.neg (.read 1))) 1 (.disj (.read 0) (.neg (.read 1))) 2 0)
  | ⟨1, _⟩ => (.write 1 (.read 0) 4)
  | ⟨2, _⟩ => (.write 1 (.conj (.disj (.read 0) (.constant true)) (.read 0)) 6)
  | ⟨3, _⟩ => (.write 0 (.conj (.neg (.read 1)) (.neg (.read 1))) 4)
  | ⟨4, _⟩ => (.branch (.disj (.conj (.read 0) (.read 1)) (.constant false)) 0 1)
  | ⟨5, _⟩ => (.branch (.read 1) 6 4)
  | ⟨6, _⟩ => (.write 1 (.disj (.read 0) (.neg (.read 1))) 2)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w214l : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.neg (.read 1))) 6 0)
  | ⟨1, _⟩ => (.write 1 (.read 0) 4)
  | ⟨2, _⟩ => (.write 1 (.conj (.disj (.read 0) (.constant true)) (.read 0)) 6)
  | ⟨3, _⟩ => (.write 0 (.conj (.neg (.read 1)) (.neg (.read 1))) 4)
  | ⟨4, _⟩ => (.branch (.disj (.conj (.read 0) (.read 1)) (.constant false)) 0 1)
  | ⟨5, _⟩ => (.branch (.read 1) 6 4)
  | ⟨6, _⟩ => (.write 1 (.disj (.read 0) (.neg (.read 1))) 2)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w214l : LocalSimulation new_w214l old_w214l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w214l old_w214l ⟨0, by decide⟩ from learned_3_general _ _ 0 (.neg (.neg (.read 1))) 1 (.disj (.read 0) (.neg (.read 1))) 2 0 6 rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w214l old_w214l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.read 0) 4 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w214l old_w214l ⟨2, by decide⟩ from learned_0_general _ _ 2 1 (.conj (.disj (.read 0) (.constant true)) (.read 0)) 6 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w214l old_w214l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.conj (.neg (.read 1)) (.neg (.read 1))) 4 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w214l old_w214l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.disj (.conj (.read 0) (.read 1)) (.constant false)) 0 1 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w214l old_w214l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.read 1) 6 4 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w214l old_w214l ⟨6, by decide⟩ from learned_0_general _ _ 6 1 (.disj (.read 0) (.neg (.read 1))) 2 rfl rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w214l {r : Nat} (right : Program 2 r) (roots : List (Config 2 7 r)) (el er : Bool)
    {s : Config 2 7 r} (h : Reach (⟨new_w214l, right, roots, el, er⟩ : Network 2 7 r) s) :
    Reach (⟨old_w214l, right, roots, el, er⟩ : Network 2 7 r) s :=
  reach_refinement ⟨new_w214l, right, roots, el, er⟩ ⟨old_w214l, right, roots, el, er⟩ sim_w214l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w215 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 0 5)
  | ⟨1, _⟩ => (.write 0 (.neg (.conj (.read 0) (.read 0))) 7)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 0) 0 (.neg (.conj (.read 0) (.read 0))) 7 6)
  | ⟨3, _⟩ => (.branch (.read 0) 2 4)
  | ⟨4, _⟩ => (.write 0 (.read 0) 0)
  | ⟨5, _⟩ => (.atomicTestWrite (.neg (.neg (.read 0))) 0 (.read 0) 0 3)
  | ⟨6, _⟩ => (.jump 5)
  | ⟨7, _⟩ => (.jump 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w215 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 0 5)
  | ⟨1, _⟩ => (.write 0 (.neg (.conj (.read 0) (.read 0))) 7)
  | ⟨2, _⟩ => (.branch (.read 0) 1 6)
  | ⟨3, _⟩ => (.branch (.read 0) 2 4)
  | ⟨4, _⟩ => (.write 0 (.read 0) 0)
  | ⟨5, _⟩ => (.branch (.neg (.neg (.read 0))) 4 3)
  | ⟨6, _⟩ => (.jump 5)
  | ⟨7, _⟩ => (.jump 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w215 : LocalSimulation new_w215 old_w215 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w215 old_w215 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w215 old_w215 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w215 old_w215 ⟨2, by decide⟩ from pc_fuse _ _ _ 1 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w215 old_w215 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w215 old_w215 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w215 old_w215 ⟨5, by decide⟩ from pc_fuse _ _ _ 4 _ _ _ _ _ rfl rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w215 old_w215 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w215 old_w215 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w215 {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w215, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w215, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w215, right, roots, el, er⟩ ⟨old_w215, right, roots, el, er⟩ sim_w215
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w215l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 0 5)
  | ⟨1, _⟩ => (.write 0 (.neg (.conj (.read 0) (.read 0))) 7)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 0) 0 (.neg (.conj (.read 0) (.read 0))) 7 6)
  | ⟨3, _⟩ => (.branch (.read 0) 2 4)
  | ⟨4, _⟩ => (.write 0 (.read 0) 0)
  | ⟨5, _⟩ => (.atomicTestWrite (.neg (.neg (.read 0))) 0 (.read 0) 0 3)
  | ⟨6, _⟩ => (.jump 5)
  | ⟨7, _⟩ => (.jump 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w215l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 0 5)
  | ⟨1, _⟩ => (.write 0 (.neg (.conj (.read 0) (.read 0))) 7)
  | ⟨2, _⟩ => (.branch (.read 0) 1 6)
  | ⟨3, _⟩ => (.branch (.read 0) 2 4)
  | ⟨4, _⟩ => (.write 0 (.read 0) 0)
  | ⟨5, _⟩ => (.branch (.neg (.neg (.read 0))) 4 3)
  | ⟨6, _⟩ => (.jump 5)
  | ⟨7, _⟩ => (.jump 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w215l : LocalSimulation new_w215l old_w215l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w215l old_w215l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.read 0) 0 5 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w215l old_w215l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.neg (.conj (.read 0) (.read 0))) 7 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w215l old_w215l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.read 0) 0 (.neg (.conj (.read 0) (.read 0))) 7 6 1 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w215l old_w215l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.read 0) 2 4 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w215l old_w215l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.read 0) 0 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w215l old_w215l ⟨5, by decide⟩ from learned_3_general _ _ 5 (.neg (.neg (.read 0))) 0 (.read 0) 0 3 4 rfl rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w215l old_w215l ⟨6, by decide⟩ from learned_2_general _ _ 6 5 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w215l old_w215l ⟨7, by decide⟩ from learned_2_general _ _ 7 2 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w215l {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w215l, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w215l, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w215l, right, roots, el, er⟩ ⟨old_w215l, right, roots, el, er⟩ sim_w215l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w218 : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 2)
  | ⟨1, _⟩ => (.branch (.neg (.read 0)) 2 4)
  | ⟨2, _⟩ => (.write 0 (.neg (.conj (.read 0) (.read 0))) 3)
  | ⟨3, _⟩ => (.branch (.conj (.read 0) (.neg (.read 0))) 4 2)
  | ⟨4, _⟩ => (.branch (.read 0) 0 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w218 : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 2)
  | ⟨1, _⟩ => (.branch (.neg (.read 0)) 2 4)
  | ⟨2, _⟩ => (.write 0 (.neg (.conj (.read 0) (.read 0))) 3)
  | ⟨3, _⟩ => (.branch (.conj (.read 0) (.neg (.read 0))) 4 2)
  | ⟨4, _⟩ => (.branch (.read 0) 0 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w218 : LocalSimulation new_w218 old_w218 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w218 old_w218 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w218 old_w218 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w218 old_w218 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w218 old_w218 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w218 old_w218 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w218 {r : Nat} (right : Program 1 r) (roots : List (Config 1 5 r)) (el er : Bool)
    {s : Config 1 5 r} (h : Reach (⟨new_w218, right, roots, el, er⟩ : Network 1 5 r) s) :
    Reach (⟨old_w218, right, roots, el, er⟩ : Network 1 5 r) s :=
  reach_refinement ⟨new_w218, right, roots, el, er⟩ ⟨old_w218, right, roots, el, er⟩ sim_w218
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w218l : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 2)
  | ⟨1, _⟩ => (.branch (.neg (.read 0)) 2 4)
  | ⟨2, _⟩ => (.write 0 (.neg (.conj (.read 0) (.read 0))) 3)
  | ⟨3, _⟩ => (.branch (.conj (.read 0) (.neg (.read 0))) 4 2)
  | ⟨4, _⟩ => (.branch (.read 0) 0 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w218l : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 2)
  | ⟨1, _⟩ => (.branch (.neg (.read 0)) 2 4)
  | ⟨2, _⟩ => (.write 0 (.neg (.conj (.read 0) (.read 0))) 3)
  | ⟨3, _⟩ => (.branch (.conj (.read 0) (.neg (.read 0))) 4 2)
  | ⟨4, _⟩ => (.branch (.read 0) 0 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w218l : LocalSimulation new_w218l old_w218l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w218l old_w218l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 0) 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w218l old_w218l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.neg (.read 0)) 2 4 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w218l old_w218l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.neg (.conj (.read 0) (.read 0))) 3 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w218l old_w218l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.conj (.read 0) (.neg (.read 0))) 4 2 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w218l old_w218l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.read 0) 0 1 rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w218l {r : Nat} (right : Program 1 r) (roots : List (Config 1 5 r)) (el er : Bool)
    {s : Config 1 5 r} (h : Reach (⟨new_w218l, right, roots, el, er⟩ : Network 1 5 r) s) :
    Reach (⟨old_w218l, right, roots, el, er⟩ : Network 1 5 r) s :=
  reach_refinement ⟨new_w218l, right, roots, el, er⟩ ⟨old_w218l, right, roots, el, er⟩ sim_w218l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w219 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 5)
  | ⟨1, _⟩ => (.atomicTestWrite (.constant true) 0 (.conj (.conj (.read 0) (.read 0)) (.neg (.constant false))) 1 7)
  | ⟨2, _⟩ => (.write 0 (.neg (.neg (.constant true))) 3)
  | ⟨3, _⟩ => (.jump 6)
  | ⟨4, _⟩ => (.atomicTestWrite (.read 0) 0 (.conj (.conj (.read 0) (.read 0)) (.neg (.constant false))) 1 2)
  | ⟨5, _⟩ => (.write 0 (.conj (.conj (.read 0) (.read 0)) (.neg (.constant false))) 1)
  | ⟨6, _⟩ => (.branch (.neg (.conj (.read 0) (.read 0))) 2 4)
  | ⟨7, _⟩ => (.jump 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w219 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 5)
  | ⟨1, _⟩ => (.branch (.constant true) 5 7)
  | ⟨2, _⟩ => (.write 0 (.neg (.neg (.constant true))) 3)
  | ⟨3, _⟩ => (.jump 6)
  | ⟨4, _⟩ => (.branch (.read 0) 5 2)
  | ⟨5, _⟩ => (.write 0 (.conj (.conj (.read 0) (.read 0)) (.neg (.constant false))) 1)
  | ⟨6, _⟩ => (.branch (.neg (.conj (.read 0) (.read 0))) 2 4)
  | ⟨7, _⟩ => (.jump 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w219 : LocalSimulation new_w219 old_w219 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w219 old_w219 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w219 old_w219 ⟨1, by decide⟩ from pc_fuse _ _ _ 5 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w219 old_w219 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w219 old_w219 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w219 old_w219 ⟨4, by decide⟩ from pc_fuse _ _ _ 5 _ _ _ _ _ rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w219 old_w219 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w219 old_w219 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w219 old_w219 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w219 {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w219, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w219, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w219, right, roots, el, er⟩ ⟨old_w219, right, roots, el, er⟩ sim_w219
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w219l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 5)
  | ⟨1, _⟩ => (.atomicTestWrite (.constant true) 0 (.conj (.conj (.read 0) (.read 0)) (.neg (.constant false))) 1 7)
  | ⟨2, _⟩ => (.write 0 (.neg (.neg (.constant true))) 3)
  | ⟨3, _⟩ => (.jump 6)
  | ⟨4, _⟩ => (.atomicTestWrite (.read 0) 0 (.conj (.conj (.read 0) (.read 0)) (.neg (.constant false))) 1 2)
  | ⟨5, _⟩ => (.write 0 (.conj (.conj (.read 0) (.read 0)) (.neg (.constant false))) 1)
  | ⟨6, _⟩ => (.branch (.neg (.conj (.read 0) (.read 0))) 2 4)
  | ⟨7, _⟩ => (.jump 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w219l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 5)
  | ⟨1, _⟩ => (.branch (.constant true) 5 7)
  | ⟨2, _⟩ => (.write 0 (.neg (.neg (.constant true))) 3)
  | ⟨3, _⟩ => (.jump 6)
  | ⟨4, _⟩ => (.branch (.read 0) 5 2)
  | ⟨5, _⟩ => (.write 0 (.conj (.conj (.read 0) (.read 0)) (.neg (.constant false))) 1)
  | ⟨6, _⟩ => (.branch (.neg (.conj (.read 0) (.read 0))) 2 4)
  | ⟨7, _⟩ => (.jump 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w219l : LocalSimulation new_w219l old_w219l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w219l old_w219l ⟨0, by decide⟩ from learned_2_general _ _ 0 5 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w219l old_w219l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.constant true) 0 (.conj (.conj (.read 0) (.read 0)) (.neg (.constant false))) 1 7 5 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w219l old_w219l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.neg (.neg (.constant true))) 3 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w219l old_w219l ⟨3, by decide⟩ from learned_2_general _ _ 3 6 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w219l old_w219l ⟨4, by decide⟩ from learned_3_general _ _ 4 (.read 0) 0 (.conj (.conj (.read 0) (.read 0)) (.neg (.constant false))) 1 2 5 rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w219l old_w219l ⟨5, by decide⟩ from learned_0_general _ _ 5 0 (.conj (.conj (.read 0) (.read 0)) (.neg (.constant false))) 1 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w219l old_w219l ⟨6, by decide⟩ from learned_1_general _ _ 6 (.neg (.conj (.read 0) (.read 0))) 2 4 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w219l old_w219l ⟨7, by decide⟩ from learned_2_general _ _ 7 7 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w219l {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w219l, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w219l, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w219l, right, roots, el, er⟩ ⟨old_w219l, right, roots, el, er⟩ sim_w219l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w221 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.disj (.conj (.constant false) (.read 0)) (.neg (.read 0))) 4)
  | ⟨1, _⟩ => (.atomicTestWrite (.neg (.conj (.read 0) (.read 0))) 0 (.read 0) 7 7)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 4)
  | ⟨4, _⟩ => (.jump 0)
  | ⟨5, _⟩ => (.write 0 (.neg (.read 0)) 4)
  | ⟨6, _⟩ => (.branch (.neg (.neg (.read 0))) 7 7)
  | ⟨7, _⟩ => (.write 0 (.read 0) 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w221 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.disj (.conj (.constant false) (.read 0)) (.neg (.read 0))) 4)
  | ⟨1, _⟩ => (.branch (.neg (.conj (.read 0) (.read 0))) 7 7)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 4)
  | ⟨4, _⟩ => (.jump 0)
  | ⟨5, _⟩ => (.write 0 (.neg (.read 0)) 4)
  | ⟨6, _⟩ => (.branch (.neg (.neg (.read 0))) 7 7)
  | ⟨7, _⟩ => (.write 0 (.read 0) 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w221 : LocalSimulation new_w221 old_w221 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w221 old_w221 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w221 old_w221 ⟨1, by decide⟩ from pc_fuse _ _ _ 7 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w221 old_w221 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w221 old_w221 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w221 old_w221 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w221 old_w221 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w221 old_w221 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w221 old_w221 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w221 {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w221, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w221, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w221, right, roots, el, er⟩ ⟨old_w221, right, roots, el, er⟩ sim_w221
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w221l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.disj (.conj (.constant false) (.read 0)) (.neg (.read 0))) 4)
  | ⟨1, _⟩ => (.atomicTestWrite (.neg (.conj (.read 0) (.read 0))) 0 (.read 0) 7 7)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 4)
  | ⟨4, _⟩ => (.jump 0)
  | ⟨5, _⟩ => (.write 0 (.neg (.read 0)) 4)
  | ⟨6, _⟩ => (.branch (.neg (.neg (.read 0))) 7 7)
  | ⟨7, _⟩ => (.write 0 (.read 0) 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w221l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.disj (.conj (.constant false) (.read 0)) (.neg (.read 0))) 4)
  | ⟨1, _⟩ => (.branch (.neg (.conj (.read 0) (.read 0))) 7 7)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 4)
  | ⟨4, _⟩ => (.jump 0)
  | ⟨5, _⟩ => (.write 0 (.neg (.read 0)) 4)
  | ⟨6, _⟩ => (.branch (.neg (.neg (.read 0))) 7 7)
  | ⟨7, _⟩ => (.write 0 (.read 0) 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w221l : LocalSimulation new_w221l old_w221l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w221l old_w221l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.disj (.conj (.constant false) (.read 0)) (.neg (.read 0))) 4 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w221l old_w221l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.neg (.conj (.read 0) (.read 0))) 0 (.read 0) 7 7 7 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w221l old_w221l ⟨2, by decide⟩ from learned_2_general _ _ 2 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w221l old_w221l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.read 0) 4 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w221l old_w221l ⟨4, by decide⟩ from learned_2_general _ _ 4 0 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w221l old_w221l ⟨5, by decide⟩ from learned_0_general _ _ 5 0 (.neg (.read 0)) 4 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w221l old_w221l ⟨6, by decide⟩ from learned_1_general _ _ 6 (.neg (.neg (.read 0))) 7 7 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w221l old_w221l ⟨7, by decide⟩ from learned_0_general _ _ 7 0 (.read 0) 7 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w221l {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w221l, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w221l, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w221l, right, roots, el, er⟩ ⟨old_w221l, right, roots, el, er⟩ sim_w221l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w227 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 2 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.jump 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w227 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 2 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.jump 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w227 : LocalSimulation new_w227 old_w227 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w227 old_w227 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w227 old_w227 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w227 old_w227 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w227 {r : Nat} (right : Program 2 r) (roots : List (Config 2 3 r)) (el er : Bool)
    {s : Config 2 3 r} (h : Reach (⟨new_w227, right, roots, el, er⟩ : Network 2 3 r) s) :
    Reach (⟨old_w227, right, roots, el, er⟩ : Network 2 3 r) s :=
  reach_refinement ⟨new_w227, right, roots, el, er⟩ ⟨old_w227, right, roots, el, er⟩ sim_w227
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w227l : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 2 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.jump 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w227l : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 2 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.jump 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w227l : LocalSimulation new_w227l old_w227l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w227l old_w227l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.read 0) 2 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w227l old_w227l ⟨1, by decide⟩ from learned_4_general _ _ 1 rfl)
    | ⟨2, _⟩ => (show PcSim new_w227l old_w227l ⟨2, by decide⟩ from learned_2_general _ _ 2 2 rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w227l {r : Nat} (right : Program 2 r) (roots : List (Config 2 3 r)) (el er : Bool)
    {s : Config 2 3 r} (h : Reach (⟨new_w227l, right, roots, el, er⟩ : Network 2 3 r) s) :
    Reach (⟨old_w227l, right, roots, el, er⟩ : Network 2 3 r) s :=
  reach_refinement ⟨new_w227l, right, roots, el, er⟩ ⟨old_w227l, right, roots, el, er⟩ sim_w227l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w228 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 1)
  | ⟨1, _⟩ => (.write 0 (.constant true) 0)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.jump 7)
  | ⟨4, _⟩ => (.atomicTestWrite (.read 1) 0 (.constant true) 6 5)
  | ⟨5, _⟩ => (.write 0 (.constant true) 6)
  | ⟨6, _⟩ => (.write 1 (.disj (.read 1) (.read 1)) 2)
  | ⟨7, _⟩ => (.write 0 (.read 1) 5)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w228 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 1)
  | ⟨1, _⟩ => (.branch (.conj (.read 0) (.neg (.read 0))) 6 1)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.jump 7)
  | ⟨4, _⟩ => (.branch (.read 1) 5 5)
  | ⟨5, _⟩ => (.write 0 (.constant true) 6)
  | ⟨6, _⟩ => (.write 1 (.disj (.read 1) (.read 1)) 2)
  | ⟨7, _⟩ => (.write 0 (.read 1) 5)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def part_w228 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 1)
  | ⟨1, _⟩ => (.branch (.conj (.read 0) (.neg (.read 0))) 6 1)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.jump 7)
  | ⟨4, _⟩ => (.branch (.read 1) 5 5)
  | ⟨5, _⟩ => (.write 0 (.constant true) 6)
  | ⟨6, _⟩ => (.write 1 (.disj (.read 1) (.read 1)) 2)
  | ⟨7, _⟩ => (.write 0 (.read 1) 5)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def netN_w228 : Network 2 8 8 := ⟨new_w228, part_w228, [⟨0, 0, 0⟩], true, true⟩
def netO_w228 : Network 2 8 8 := ⟨old_w228, part_w228, [⟨0, 0, 0⟩], true, true⟩
def reachO_w228 : List (Config 2 8 8) := [⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 0, 0⟩, ⟨1, 1, 0⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w228 :
    Reach netN_w228 (⟨0, 0, 1⟩ : Config 2 8 8) ∧
      ¬ Reach netO_w228 (⟨0, 0, 1⟩ : Config 2 8 8) :=
  ⟨reach_of_trace netN_w228 [⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨0, 0, 1⟩] _ (by decide),
   unreach_of_check netO_w228 reachO_w228 _ (by decide)⟩

def new_w230 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.read 1) 1 (.neg (.read 1)) 3 0)
  | ⟨1, _⟩ => (.write 1 (.neg (.read 1)) 3)
  | ⟨2, _⟩ => (.write 0 (.read 1) 3)
  | ⟨3, _⟩ => (.write 1 (.read 1) 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w230 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 1 0)
  | ⟨1, _⟩ => (.write 1 (.neg (.read 1)) 3)
  | ⟨2, _⟩ => (.write 0 (.read 1) 3)
  | ⟨3, _⟩ => (.write 1 (.read 1) 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w230 : LocalSimulation new_w230 old_w230 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w230 old_w230 ⟨0, by decide⟩ from pc_fuse _ _ _ 1 _ _ _ _ _ rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w230 old_w230 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w230 old_w230 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w230 old_w230 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w230 {r : Nat} (right : Program 2 r) (roots : List (Config 2 4 r)) (el er : Bool)
    {s : Config 2 4 r} (h : Reach (⟨new_w230, right, roots, el, er⟩ : Network 2 4 r) s) :
    Reach (⟨old_w230, right, roots, el, er⟩ : Network 2 4 r) s :=
  reach_refinement ⟨new_w230, right, roots, el, er⟩ ⟨old_w230, right, roots, el, er⟩ sim_w230
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w230l : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.read 1) 1 (.neg (.read 1)) 3 0)
  | ⟨1, _⟩ => (.write 1 (.neg (.read 1)) 3)
  | ⟨2, _⟩ => (.write 0 (.read 1) 3)
  | ⟨3, _⟩ => (.write 1 (.read 1) 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w230l : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 1 0)
  | ⟨1, _⟩ => (.write 1 (.neg (.read 1)) 3)
  | ⟨2, _⟩ => (.write 0 (.read 1) 3)
  | ⟨3, _⟩ => (.write 1 (.read 1) 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w230l : LocalSimulation new_w230l old_w230l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w230l old_w230l ⟨0, by decide⟩ from learned_3_general _ _ 0 (.read 1) 1 (.neg (.read 1)) 3 0 1 rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w230l old_w230l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.neg (.read 1)) 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w230l old_w230l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.read 1) 3 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w230l old_w230l ⟨3, by decide⟩ from learned_0_general _ _ 3 1 (.read 1) 1 rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w230l {r : Nat} (right : Program 2 r) (roots : List (Config 2 4 r)) (el er : Bool)
    {s : Config 2 4 r} (h : Reach (⟨new_w230l, right, roots, el, er⟩ : Network 2 4 r) s) :
    Reach (⟨old_w230l, right, roots, el, er⟩ : Network 2 4 r) s :=
  reach_refinement ⟨new_w230l, right, roots, el, er⟩ ⟨old_w230l, right, roots, el, er⟩ sim_w230l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w232 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.read 0) 1 (.conj (.read 0) (.neg (.read 1))) 1 0)
  | ⟨1, _⟩ => (.write 1 (.read 0) 0)
  | ⟨2, _⟩ => (.write 1 (.conj (.read 0) (.neg (.read 1))) 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w232 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 2 0)
  | ⟨1, _⟩ => (.write 1 (.read 0) 0)
  | ⟨2, _⟩ => (.write 1 (.conj (.read 0) (.neg (.read 1))) 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w232 : LocalSimulation new_w232 old_w232 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w232 old_w232 ⟨0, by decide⟩ from pc_fuse _ _ _ 2 _ _ _ _ _ rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w232 old_w232 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w232 old_w232 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w232 {r : Nat} (right : Program 2 r) (roots : List (Config 2 3 r)) (el er : Bool)
    {s : Config 2 3 r} (h : Reach (⟨new_w232, right, roots, el, er⟩ : Network 2 3 r) s) :
    Reach (⟨old_w232, right, roots, el, er⟩ : Network 2 3 r) s :=
  reach_refinement ⟨new_w232, right, roots, el, er⟩ ⟨old_w232, right, roots, el, er⟩ sim_w232
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w232l : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.read 0) 1 (.conj (.read 0) (.neg (.read 1))) 1 0)
  | ⟨1, _⟩ => (.write 1 (.read 0) 0)
  | ⟨2, _⟩ => (.write 1 (.conj (.read 0) (.neg (.read 1))) 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w232l : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 2 0)
  | ⟨1, _⟩ => (.write 1 (.read 0) 0)
  | ⟨2, _⟩ => (.write 1 (.conj (.read 0) (.neg (.read 1))) 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w232l : LocalSimulation new_w232l old_w232l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w232l old_w232l ⟨0, by decide⟩ from learned_3_general _ _ 0 (.read 0) 1 (.conj (.read 0) (.neg (.read 1))) 1 0 2 rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w232l old_w232l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.read 0) 0 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w232l old_w232l ⟨2, by decide⟩ from learned_0_general _ _ 2 1 (.conj (.read 0) (.neg (.read 1))) 1 rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w232l {r : Nat} (right : Program 2 r) (roots : List (Config 2 3 r)) (el er : Bool)
    {s : Config 2 3 r} (h : Reach (⟨new_w232l, right, roots, el, er⟩ : Network 2 3 r) s) :
    Reach (⟨old_w232l, right, roots, el, er⟩ : Network 2 3 r) s :=
  reach_refinement ⟨new_w232l, right, roots, el, er⟩ ⟨old_w232l, right, roots, el, er⟩ sim_w232l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w233 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 0)) 0 0)
  | ⟨1, _⟩ => (.write 2 (.read 0) 0)
  | ⟨2, _⟩ => (.branch (.read 1) 1 1)
  | ⟨3, _⟩ => (.branch (.read 0) 1 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w233 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 0)) 0 0)
  | ⟨1, _⟩ => (.write 2 (.read 0) 0)
  | ⟨2, _⟩ => (.branch (.read 1) 1 1)
  | ⟨3, _⟩ => (.branch (.read 0) 1 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w233 : LocalSimulation new_w233 old_w233 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w233 old_w233 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w233 old_w233 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w233 old_w233 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w233 old_w233 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w233 {r : Nat} (right : Program 3 r) (roots : List (Config 3 4 r)) (el er : Bool)
    {s : Config 3 4 r} (h : Reach (⟨new_w233, right, roots, el, er⟩ : Network 3 4 r) s) :
    Reach (⟨old_w233, right, roots, el, er⟩ : Network 3 4 r) s :=
  reach_refinement ⟨new_w233, right, roots, el, er⟩ ⟨old_w233, right, roots, el, er⟩ sim_w233
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w233l : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 0)) 0 0)
  | ⟨1, _⟩ => (.write 2 (.read 0) 0)
  | ⟨2, _⟩ => (.branch (.read 1) 1 1)
  | ⟨3, _⟩ => (.branch (.read 0) 1 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w233l : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 0)) 0 0)
  | ⟨1, _⟩ => (.write 2 (.read 0) 0)
  | ⟨2, _⟩ => (.branch (.read 1) 1 1)
  | ⟨3, _⟩ => (.branch (.read 0) 1 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w233l : LocalSimulation new_w233l old_w233l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w233l old_w233l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.neg (.read 0)) 0 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w233l old_w233l ⟨1, by decide⟩ from learned_0_general _ _ 1 2 (.read 0) 0 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w233l old_w233l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.read 1) 1 1 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w233l old_w233l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.read 0) 1 3 rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w233l {r : Nat} (right : Program 3 r) (roots : List (Config 3 4 r)) (el er : Bool)
    {s : Config 3 4 r} (h : Reach (⟨new_w233l, right, roots, el, er⟩ : Network 3 4 r) s) :
    Reach (⟨old_w233l, right, roots, el, er⟩ : Network 3 4 r) s :=
  reach_refinement ⟨new_w233l, right, roots, el, er⟩ ⟨old_w233l, right, roots, el, er⟩ sim_w233l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w236 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.neg (.read 0))) 1)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 0) 0 (.conj (.read 0) (.read 0)) 2 2)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 0) (.read 0)) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w236 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.neg (.read 0))) 1)
  | ⟨1, _⟩ => (.branch (.read 0) 2 2)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 0) (.read 0)) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w236 : LocalSimulation new_w236 old_w236 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w236 old_w236 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w236 old_w236 ⟨1, by decide⟩ from pc_fuse _ _ _ 2 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w236 old_w236 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w236 {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w236, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w236, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w236, right, roots, el, er⟩ ⟨old_w236, right, roots, el, er⟩ sim_w236
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w236l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.neg (.read 0))) 1)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 0) 0 (.conj (.read 0) (.read 0)) 2 2)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 0) (.read 0)) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w236l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.neg (.read 0))) 1)
  | ⟨1, _⟩ => (.branch (.read 0) 2 2)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 0) (.read 0)) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w236l : LocalSimulation new_w236l old_w236l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w236l old_w236l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.neg (.neg (.read 0))) 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w236l old_w236l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.read 0) 0 (.conj (.read 0) (.read 0)) 2 2 2 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w236l old_w236l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.conj (.read 0) (.read 0)) 2 rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w236l {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w236l, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w236l, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w236l, right, roots, el, er⟩ ⟨old_w236l, right, roots, el, er⟩ sim_w236l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w246 : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.constant true) 0)
  | ⟨1, _⟩ => (.atomicTestWrite (.neg (.neg (.constant true))) 0 (.read 1) 4 4)
  | ⟨2, _⟩ => (.write 1 (.read 1) 1)
  | ⟨3, _⟩ => (.write 0 (.read 1) 4)
  | ⟨4, _⟩ => (.write 0 (.conj (.read 0) (.disj (.read 0) (.read 0))) 5)
  | ⟨5, _⟩ => (.branch (.neg (.neg (.read 0))) 1 2)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w246 : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 2 5)
  | ⟨1, _⟩ => (.branch (.neg (.neg (.constant true))) 3 4)
  | ⟨2, _⟩ => (.write 1 (.read 1) 1)
  | ⟨3, _⟩ => (.write 0 (.read 1) 4)
  | ⟨4, _⟩ => (.write 0 (.conj (.read 0) (.disj (.read 0) (.read 0))) 5)
  | ⟨5, _⟩ => (.branch (.neg (.neg (.read 0))) 1 2)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def part_w246 : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 2 5)
  | ⟨1, _⟩ => (.branch (.neg (.neg (.constant true))) 3 4)
  | ⟨2, _⟩ => (.write 1 (.read 1) 1)
  | ⟨3, _⟩ => (.write 0 (.read 1) 4)
  | ⟨4, _⟩ => (.write 0 (.conj (.read 0) (.disj (.read 0) (.read 0))) 5)
  | ⟨5, _⟩ => (.branch (.neg (.neg (.read 0))) 1 2)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def netN_w246 : Network 2 6 6 := ⟨new_w246, part_w246, [⟨0, 0, 0⟩], true, true⟩
def netO_w246 : Network 2 6 6 := ⟨old_w246, part_w246, [⟨0, 0, 0⟩], true, true⟩
def reachO_w246 : List (Config 2 6 6) := [⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 2, 0⟩, ⟨0, 3, 0⟩, ⟨0, 4, 0⟩, ⟨0, 5, 0⟩, ⟨1, 0, 0⟩, ⟨1, 1, 0⟩, ⟨1, 2, 0⟩, ⟨1, 3, 0⟩, ⟨1, 4, 0⟩, ⟨1, 5, 0⟩, ⟨2, 0, 0⟩, ⟨2, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 3, 0⟩, ⟨2, 4, 0⟩, ⟨2, 5, 0⟩, ⟨3, 0, 0⟩, ⟨3, 1, 0⟩, ⟨3, 2, 0⟩, ⟨3, 3, 0⟩, ⟨3, 4, 0⟩, ⟨3, 5, 0⟩, ⟨4, 0, 0⟩, ⟨4, 1, 0⟩, ⟨4, 2, 0⟩, ⟨4, 3, 0⟩, ⟨4, 4, 0⟩, ⟨4, 5, 0⟩, ⟨5, 0, 0⟩, ⟨5, 1, 0⟩, ⟨5, 2, 0⟩, ⟨5, 3, 0⟩, ⟨5, 4, 0⟩, ⟨5, 5, 0⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w246 :
    Reach netN_w246 (⟨0, 0, 1⟩ : Config 2 6 6) ∧
      ¬ Reach netO_w246 (⟨0, 0, 1⟩ : Config 2 6 6) :=
  ⟨reach_of_trace netN_w246 [⟨0, 0, 0⟩, ⟨0, 0, 1⟩] _ (by decide),
   unreach_of_check netO_w246 reachO_w246 _ (by decide)⟩

def new_w248 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.atomicTestWrite (.read 0) 0 (.disj (.read 0) (.read 0)) 1 1)
  | ⟨2, _⟩ => (.branch (.conj (.disj (.read 0) (.read 0)) (.read 0)) 5 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 0)
  | ⟨4, _⟩ => (.write 0 (.disj (.read 0) (.read 0)) 1)
  | ⟨5, _⟩ => (.write 0 (.read 0) 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w248 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.branch (.read 0) 4 1)
  | ⟨2, _⟩ => (.branch (.conj (.disj (.read 0) (.read 0)) (.read 0)) 5 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 0)
  | ⟨4, _⟩ => (.write 0 (.disj (.read 0) (.read 0)) 1)
  | ⟨5, _⟩ => (.write 0 (.read 0) 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w248 : LocalSimulation new_w248 old_w248 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w248 old_w248 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w248 old_w248 ⟨1, by decide⟩ from pc_fuse _ _ _ 4 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w248 old_w248 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w248 old_w248 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w248 old_w248 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w248 old_w248 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w248 {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w248, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w248, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w248, right, roots, el, er⟩ ⟨old_w248, right, roots, el, er⟩ sim_w248
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w248l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.atomicTestWrite (.read 0) 0 (.disj (.read 0) (.read 0)) 1 1)
  | ⟨2, _⟩ => (.branch (.conj (.disj (.read 0) (.read 0)) (.read 0)) 5 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 0)
  | ⟨4, _⟩ => (.write 0 (.disj (.read 0) (.read 0)) 1)
  | ⟨5, _⟩ => (.write 0 (.read 0) 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w248l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.branch (.read 0) 4 1)
  | ⟨2, _⟩ => (.branch (.conj (.disj (.read 0) (.read 0)) (.read 0)) 5 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 0)
  | ⟨4, _⟩ => (.write 0 (.disj (.read 0) (.read 0)) 1)
  | ⟨5, _⟩ => (.write 0 (.read 0) 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w248l : LocalSimulation new_w248l old_w248l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w248l old_w248l ⟨0, by decide⟩ from learned_4_general _ _ 0 rfl)
    | ⟨1, _⟩ => (show PcSim new_w248l old_w248l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.read 0) 0 (.disj (.read 0) (.read 0)) 1 1 4 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w248l old_w248l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.conj (.disj (.read 0) (.read 0)) (.read 0)) 5 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w248l old_w248l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.read 0) 0 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w248l old_w248l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.disj (.read 0) (.read 0)) 1 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w248l old_w248l ⟨5, by decide⟩ from learned_0_general _ _ 5 0 (.read 0) 4 rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w248l {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w248l, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w248l, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w248l, right, roots, el, er⟩ ⟨old_w248l, right, roots, el, er⟩ sim_w248l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w251 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.disj (.read 0) (.read 0))) 0)
  | ⟨1, _⟩ => (.write 1 (.conj (.constant true) (.disj (.read 0) (.read 1))) 2)
  | ⟨2, _⟩ => (.branch (.conj (.neg (.read 1)) (.read 0)) 0 1)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.atomicTestWrite (.neg (.read 0)) 1 (.constant false) 0 1)
  | ⟨5, _⟩ => (.branch (.constant false) 3 3)
  | ⟨6, _⟩ => (.write 1 (.constant false) 0)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w251 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.disj (.read 0) (.read 0))) 0)
  | ⟨1, _⟩ => (.write 1 (.conj (.constant true) (.disj (.read 0) (.read 1))) 2)
  | ⟨2, _⟩ => (.branch (.conj (.neg (.read 1)) (.read 0)) 0 1)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.branch (.neg (.read 0)) 6 1)
  | ⟨5, _⟩ => (.branch (.constant false) 3 3)
  | ⟨6, _⟩ => (.write 1 (.constant false) 0)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w251 : LocalSimulation new_w251 old_w251 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w251 old_w251 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w251 old_w251 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w251 old_w251 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w251 old_w251 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w251 old_w251 ⟨4, by decide⟩ from pc_fuse _ _ _ 6 _ _ _ _ _ rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w251 old_w251 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w251 old_w251 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w251 {r : Nat} (right : Program 2 r) (roots : List (Config 2 7 r)) (el er : Bool)
    {s : Config 2 7 r} (h : Reach (⟨new_w251, right, roots, el, er⟩ : Network 2 7 r) s) :
    Reach (⟨old_w251, right, roots, el, er⟩ : Network 2 7 r) s :=
  reach_refinement ⟨new_w251, right, roots, el, er⟩ ⟨old_w251, right, roots, el, er⟩ sim_w251
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w251l : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.disj (.read 0) (.read 0))) 0)
  | ⟨1, _⟩ => (.write 1 (.conj (.constant true) (.disj (.read 0) (.read 1))) 2)
  | ⟨2, _⟩ => (.branch (.conj (.neg (.read 1)) (.read 0)) 0 1)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.atomicTestWrite (.neg (.read 0)) 1 (.constant false) 0 1)
  | ⟨5, _⟩ => (.branch (.constant false) 3 3)
  | ⟨6, _⟩ => (.write 1 (.constant false) 0)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w251l : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.disj (.read 0) (.read 0))) 0)
  | ⟨1, _⟩ => (.write 1 (.conj (.constant true) (.disj (.read 0) (.read 1))) 2)
  | ⟨2, _⟩ => (.branch (.conj (.neg (.read 1)) (.read 0)) 0 1)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.branch (.neg (.read 0)) 6 1)
  | ⟨5, _⟩ => (.branch (.constant false) 3 3)
  | ⟨6, _⟩ => (.write 1 (.constant false) 0)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w251l : LocalSimulation new_w251l old_w251l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w251l old_w251l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.neg (.disj (.read 0) (.read 0))) 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w251l old_w251l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.conj (.constant true) (.disj (.read 0) (.read 1))) 2 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w251l old_w251l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.conj (.neg (.read 1)) (.read 0)) 0 1 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w251l old_w251l ⟨3, by decide⟩ from learned_4_general _ _ 3 rfl)
    | ⟨4, _⟩ => (show PcSim new_w251l old_w251l ⟨4, by decide⟩ from learned_3_general _ _ 4 (.neg (.read 0)) 1 (.constant false) 0 1 6 rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w251l old_w251l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.constant false) 3 3 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w251l old_w251l ⟨6, by decide⟩ from learned_0_general _ _ 6 1 (.constant false) 0 rfl rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w251l {r : Nat} (right : Program 2 r) (roots : List (Config 2 7 r)) (el er : Bool)
    {s : Config 2 7 r} (h : Reach (⟨new_w251l, right, roots, el, er⟩ : Network 2 7 r) s) :
    Reach (⟨old_w251l, right, roots, el, er⟩ : Network 2 7 r) s :=
  reach_refinement ⟨new_w251l, right, roots, el, er⟩ ⟨old_w251l, right, roots, el, er⟩ sim_w251l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w253 : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.conj (.constant false) (.disj (.read 0) (.read 0))) 1 (.read 0) 1 3)
  | ⟨1, _⟩ => (.write 1 (.read 0) 1)
  | ⟨2, _⟩ => (.branch (.read 1) 2 2)
  | ⟨3, _⟩ => (.write 1 (.disj (.read 1) (.conj (.read 1) (.read 1))) 5)
  | ⟨4, _⟩ => (.branch (.conj (.read 0) (.read 0)) 5 4)
  | ⟨5, _⟩ => (.write 1 (.read 0) 3)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w253 : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.constant false) (.disj (.read 0) (.read 0))) 1 3)
  | ⟨1, _⟩ => (.write 1 (.read 0) 1)
  | ⟨2, _⟩ => (.branch (.read 1) 2 2)
  | ⟨3, _⟩ => (.write 1 (.disj (.read 1) (.conj (.read 1) (.read 1))) 5)
  | ⟨4, _⟩ => (.branch (.conj (.read 0) (.read 0)) 5 4)
  | ⟨5, _⟩ => (.write 1 (.read 0) 3)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w253 : LocalSimulation new_w253 old_w253 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w253 old_w253 ⟨0, by decide⟩ from pc_fuse _ _ _ 1 _ _ _ _ _ rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w253 old_w253 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w253 old_w253 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w253 old_w253 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w253 old_w253 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w253 old_w253 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w253 {r : Nat} (right : Program 2 r) (roots : List (Config 2 6 r)) (el er : Bool)
    {s : Config 2 6 r} (h : Reach (⟨new_w253, right, roots, el, er⟩ : Network 2 6 r) s) :
    Reach (⟨old_w253, right, roots, el, er⟩ : Network 2 6 r) s :=
  reach_refinement ⟨new_w253, right, roots, el, er⟩ ⟨old_w253, right, roots, el, er⟩ sim_w253
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w253l : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.conj (.constant false) (.disj (.read 0) (.read 0))) 1 (.read 0) 1 3)
  | ⟨1, _⟩ => (.write 1 (.read 0) 1)
  | ⟨2, _⟩ => (.branch (.read 1) 2 2)
  | ⟨3, _⟩ => (.write 1 (.disj (.read 1) (.conj (.read 1) (.read 1))) 5)
  | ⟨4, _⟩ => (.branch (.conj (.read 0) (.read 0)) 5 4)
  | ⟨5, _⟩ => (.write 1 (.read 0) 3)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w253l : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.constant false) (.disj (.read 0) (.read 0))) 1 3)
  | ⟨1, _⟩ => (.write 1 (.read 0) 1)
  | ⟨2, _⟩ => (.branch (.read 1) 2 2)
  | ⟨3, _⟩ => (.write 1 (.disj (.read 1) (.conj (.read 1) (.read 1))) 5)
  | ⟨4, _⟩ => (.branch (.conj (.read 0) (.read 0)) 5 4)
  | ⟨5, _⟩ => (.write 1 (.read 0) 3)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w253l : LocalSimulation new_w253l old_w253l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w253l old_w253l ⟨0, by decide⟩ from learned_3_general _ _ 0 (.conj (.constant false) (.disj (.read 0) (.read 0))) 1 (.read 0) 1 3 1 rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w253l old_w253l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.read 0) 1 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w253l old_w253l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.read 1) 2 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w253l old_w253l ⟨3, by decide⟩ from learned_0_general _ _ 3 1 (.disj (.read 1) (.conj (.read 1) (.read 1))) 5 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w253l old_w253l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.conj (.read 0) (.read 0)) 5 4 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w253l old_w253l ⟨5, by decide⟩ from learned_0_general _ _ 5 1 (.read 0) 3 rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w253l {r : Nat} (right : Program 2 r) (roots : List (Config 2 6 r)) (el er : Bool)
    {s : Config 2 6 r} (h : Reach (⟨new_w253l, right, roots, el, er⟩ : Network 2 6 r) s) :
    Reach (⟨old_w253l, right, roots, el, er⟩ : Network 2 6 r) s :=
  reach_refinement ⟨new_w253l, right, roots, el, er⟩ ⟨old_w253l, right, roots, el, er⟩ sim_w253l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w257 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 2) 0)
  | ⟨1, _⟩ => (.write 1 (.read 1) 1)
  | ⟨2, _⟩ => (.branch (.disj (.neg (.read 0)) (.read 0)) 1 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w257 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 2) 0)
  | ⟨1, _⟩ => (.write 1 (.read 1) 1)
  | ⟨2, _⟩ => (.branch (.disj (.neg (.read 0)) (.read 0)) 1 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w257 : LocalSimulation new_w257 old_w257 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w257 old_w257 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w257 old_w257 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w257 old_w257 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w257 {r : Nat} (right : Program 3 r) (roots : List (Config 3 3 r)) (el er : Bool)
    {s : Config 3 3 r} (h : Reach (⟨new_w257, right, roots, el, er⟩ : Network 3 3 r) s) :
    Reach (⟨old_w257, right, roots, el, er⟩ : Network 3 3 r) s :=
  reach_refinement ⟨new_w257, right, roots, el, er⟩ ⟨old_w257, right, roots, el, er⟩ sim_w257
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w257l : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 2) 0)
  | ⟨1, _⟩ => (.write 1 (.read 1) 1)
  | ⟨2, _⟩ => (.branch (.disj (.neg (.read 0)) (.read 0)) 1 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w257l : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 2) 0)
  | ⟨1, _⟩ => (.write 1 (.read 1) 1)
  | ⟨2, _⟩ => (.branch (.disj (.neg (.read 0)) (.read 0)) 1 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w257l : LocalSimulation new_w257l old_w257l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w257l old_w257l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 2) 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w257l old_w257l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.read 1) 1 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w257l old_w257l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.disj (.neg (.read 0)) (.read 0)) 1 1 rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w257l {r : Nat} (right : Program 3 r) (roots : List (Config 3 3 r)) (el er : Bool)
    {s : Config 3 3 r} (h : Reach (⟨new_w257l, right, roots, el, er⟩ : Network 3 3 r) s) :
    Reach (⟨old_w257l, right, roots, el, er⟩ : Network 3 3 r) s :=
  reach_refinement ⟨new_w257l, right, roots, el, er⟩ ⟨old_w257l, right, roots, el, er⟩ sim_w257l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w259 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 2)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.write 1 (.neg (.disj (.neg (.constant true)) (.conj (.constant false) (.read 2)))) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w259 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 1)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.write 1 (.disj (.neg (.constant true)) (.conj (.constant false) (.read 2))) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def part_w259 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 2)
  | ⟨1, _⟩ => (.jump 2)
  | ⟨2, _⟩ => (.write 1 (.neg (.disj (.neg (.constant true)) (.conj (.constant false) (.read 2)))) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def netN_w259 : Network 3 3 3 := ⟨new_w259, part_w259, [⟨0, 0, 0⟩], true, true⟩
def netO_w259 : Network 3 3 3 := ⟨old_w259, part_w259, [⟨0, 0, 0⟩], true, true⟩
def reachO_w259 : List (Config 3 3 3) := [⟨0, 0, 0⟩, ⟨0, 2, 0⟩, ⟨0, 2, 2⟩, ⟨1, 0, 0⟩, ⟨1, 2, 0⟩, ⟨1, 2, 2⟩, ⟨2, 0, 0⟩, ⟨2, 2, 0⟩, ⟨2, 2, 2⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w259 :
    Reach netN_w259 (⟨2, 0, 2⟩ : Config 3 3 3) ∧
      ¬ Reach netO_w259 (⟨2, 0, 2⟩ : Config 3 3 3) :=
  ⟨reach_of_trace netN_w259 [⟨0, 0, 0⟩, ⟨2, 0, 0⟩, ⟨2, 0, 2⟩] _ (by decide),
   unreach_of_check netO_w259 reachO_w259 _ (by decide)⟩

def new_w264 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.read 0) 1 (.read 1) 2 4)
  | ⟨1, _⟩ => (.branch (.read 1) 1 2)
  | ⟨2, _⟩ => (.write 0 (.read 0) 2)
  | ⟨3, _⟩ => (.write 1 (.read 1) 2)
  | ⟨4, _⟩ => (.branch (.read 1) 4 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w264 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 3 4)
  | ⟨1, _⟩ => (.branch (.read 1) 1 2)
  | ⟨2, _⟩ => (.write 0 (.read 0) 2)
  | ⟨3, _⟩ => (.write 1 (.read 1) 2)
  | ⟨4, _⟩ => (.branch (.read 1) 1 4)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def part_w264 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.read 0) 1 (.read 1) 2 4)
  | ⟨1, _⟩ => (.branch (.read 1) 1 2)
  | ⟨2, _⟩ => (.write 0 (.read 0) 2)
  | ⟨3, _⟩ => (.write 1 (.read 1) 2)
  | ⟨4, _⟩ => (.branch (.read 1) 4 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def netN_w264 : Network 2 5 5 := ⟨new_w264, part_w264, [⟨0, 0, 0⟩], true, true⟩
def netO_w264 : Network 2 5 5 := ⟨old_w264, part_w264, [⟨0, 0, 0⟩], true, true⟩
def reachO_w264 : List (Config 2 5 5) := [⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 2, 0⟩, ⟨0, 4, 0⟩, ⟨4, 0, 0⟩, ⟨4, 1, 0⟩, ⟨4, 2, 0⟩, ⟨4, 4, 0⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w264 :
    Reach netN_w264 (⟨1, 0, 0⟩ : Config 2 5 5) ∧
      ¬ Reach netO_w264 (⟨1, 0, 0⟩ : Config 2 5 5) :=
  ⟨reach_of_trace netN_w264 [⟨0, 0, 0⟩, ⟨4, 0, 0⟩, ⟨1, 0, 0⟩] _ (by decide),
   unreach_of_check netO_w264 reachO_w264 _ (by decide)⟩

def new_w269 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 5)
  | ⟨1, _⟩ => (.branch (.neg (.conj (.read 0) (.read 1))) 6 4)
  | ⟨2, _⟩ => (.branch (.neg (.read 1)) 3 5)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨4, _⟩ => (.write 1 (.disj (.read 0) (.constant false)) 4)
  | ⟨5, _⟩ => (.jump 5)
  | ⟨6, _⟩ => (.jump 2)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w269 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 4)
  | ⟨1, _⟩ => (.branch (.neg (.conj (.read 0) (.read 1))) 6 4)
  | ⟨2, _⟩ => (.branch (.neg (.read 1)) 3 5)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨4, _⟩ => (.write 1 (.disj (.read 0) (.constant false)) 4)
  | ⟨5, _⟩ => (.jump 5)
  | ⟨6, _⟩ => (.jump 2)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def part_w269 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 5)
  | ⟨1, _⟩ => (.branch (.neg (.conj (.read 0) (.read 1))) 6 4)
  | ⟨2, _⟩ => (.branch (.neg (.read 1)) 3 5)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨4, _⟩ => (.write 1 (.disj (.read 0) (.constant false)) 4)
  | ⟨5, _⟩ => (.jump 5)
  | ⟨6, _⟩ => (.jump 2)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def netN_w269 : Network 2 7 7 := ⟨new_w269, part_w269, [⟨0, 0, 0⟩], true, true⟩
def netO_w269 : Network 2 7 7 := ⟨old_w269, part_w269, [⟨0, 0, 0⟩], true, true⟩
def reachO_w269 : List (Config 2 7 7) := [⟨0, 0, 0⟩, ⟨0, 5, 0⟩, ⟨4, 0, 0⟩, ⟨4, 5, 0⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w269 :
    Reach netN_w269 (⟨5, 0, 0⟩ : Config 2 7 7) ∧
      ¬ Reach netO_w269 (⟨5, 0, 0⟩ : Config 2 7 7) :=
  ⟨reach_of_trace netN_w269 [⟨0, 0, 0⟩, ⟨5, 0, 0⟩] _ (by decide),
   unreach_of_check netO_w269 reachO_w269 _ (by decide)⟩

def new_w270 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 6 4)
  | ⟨1, _⟩ => (.write 1 (.read 1) 5)
  | ⟨2, _⟩ => (.write 0 (.read 2) 3)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.write 0 (.neg (.neg (.read 2))) 7)
  | ⟨5, _⟩ => (.write 1 (.neg (.constant true)) 1)
  | ⟨6, _⟩ => (.write 2 (.read 1) 1)
  | ⟨7, _⟩ => (.atomicTestWrite (.read 1) 1 (.read 1) 5 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w270 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 6 4)
  | ⟨1, _⟩ => (.write 1 (.read 1) 5)
  | ⟨2, _⟩ => (.write 0 (.read 2) 3)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.write 0 (.neg (.neg (.read 2))) 7)
  | ⟨5, _⟩ => (.write 1 (.neg (.constant true)) 1)
  | ⟨6, _⟩ => (.write 2 (.read 1) 1)
  | ⟨7, _⟩ => (.branch (.read 1) 1 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w270 : LocalSimulation new_w270 old_w270 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w270 old_w270 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w270 old_w270 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w270 old_w270 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w270 old_w270 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w270 old_w270 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w270 old_w270 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w270 old_w270 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w270 old_w270 ⟨7, by decide⟩ from pc_fuse _ _ _ 1 _ _ _ _ _ rfl rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w270 {r : Nat} (right : Program 3 r) (roots : List (Config 3 8 r)) (el er : Bool)
    {s : Config 3 8 r} (h : Reach (⟨new_w270, right, roots, el, er⟩ : Network 3 8 r) s) :
    Reach (⟨old_w270, right, roots, el, er⟩ : Network 3 8 r) s :=
  reach_refinement ⟨new_w270, right, roots, el, er⟩ ⟨old_w270, right, roots, el, er⟩ sim_w270
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w270l : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 6 4)
  | ⟨1, _⟩ => (.write 1 (.read 1) 5)
  | ⟨2, _⟩ => (.write 0 (.read 2) 3)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.write 0 (.neg (.neg (.read 2))) 7)
  | ⟨5, _⟩ => (.write 1 (.neg (.constant true)) 1)
  | ⟨6, _⟩ => (.write 2 (.read 1) 1)
  | ⟨7, _⟩ => (.atomicTestWrite (.read 1) 1 (.read 1) 5 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w270l : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 6 4)
  | ⟨1, _⟩ => (.write 1 (.read 1) 5)
  | ⟨2, _⟩ => (.write 0 (.read 2) 3)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.write 0 (.neg (.neg (.read 2))) 7)
  | ⟨5, _⟩ => (.write 1 (.neg (.constant true)) 1)
  | ⟨6, _⟩ => (.write 2 (.read 1) 1)
  | ⟨7, _⟩ => (.branch (.read 1) 1 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w270l : LocalSimulation new_w270l old_w270l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w270l old_w270l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.read 1) 6 4 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w270l old_w270l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.read 1) 5 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w270l old_w270l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.read 2) 3 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w270l old_w270l ⟨3, by decide⟩ from learned_4_general _ _ 3 rfl)
    | ⟨4, _⟩ => (show PcSim new_w270l old_w270l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.neg (.neg (.read 2))) 7 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w270l old_w270l ⟨5, by decide⟩ from learned_0_general _ _ 5 1 (.neg (.constant true)) 1 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w270l old_w270l ⟨6, by decide⟩ from learned_0_general _ _ 6 2 (.read 1) 1 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w270l old_w270l ⟨7, by decide⟩ from learned_3_general _ _ 7 (.read 1) 1 (.read 1) 5 4 1 rfl rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w270l {r : Nat} (right : Program 3 r) (roots : List (Config 3 8 r)) (el er : Bool)
    {s : Config 3 8 r} (h : Reach (⟨new_w270l, right, roots, el, er⟩ : Network 3 8 r) s) :
    Reach (⟨old_w270l, right, roots, el, er⟩ : Network 3 8 r) s :=
  reach_refinement ⟨new_w270l, right, roots, el, er⟩ ⟨old_w270l, right, roots, el, er⟩ sim_w270l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w273 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 2)
  | ⟨1, _⟩ => (.write 0 (.read 0) 0)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w273 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 2)
  | ⟨1, _⟩ => (.write 0 (.read 0) 0)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w273 : LocalSimulation new_w273 old_w273 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w273 old_w273 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w273 old_w273 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w273 old_w273 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w273 {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w273, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w273, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w273, right, roots, el, er⟩ ⟨old_w273, right, roots, el, er⟩ sim_w273
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w273l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 2)
  | ⟨1, _⟩ => (.write 0 (.read 0) 0)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w273l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 2)
  | ⟨1, _⟩ => (.write 0 (.read 0) 0)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w273l : LocalSimulation new_w273l old_w273l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w273l old_w273l ⟨0, by decide⟩ from learned_2_general _ _ 0 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w273l old_w273l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.read 0) 0 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w273l old_w273l ⟨2, by decide⟩ from learned_2_general _ _ 2 2 rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w273l {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w273l, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w273l, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w273l, right, roots, el, er⟩ ⟨old_w273l, right, roots, el, er⟩ sim_w273l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w276 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.neg (.neg (.read 0))) 1)
  | ⟨1, _⟩ => (.atomicTestWrite (.conj (.disj (.read 0) (.constant false)) (.constant true)) 2 (.neg (.neg (.read 0))) 1 2)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 0) (.read 0)) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w276 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.neg (.neg (.read 0))) 1)
  | ⟨1, _⟩ => (.branch (.conj (.disj (.read 0) (.constant false)) (.constant true)) 0 2)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 0) (.read 0)) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w276 : LocalSimulation new_w276 old_w276 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w276 old_w276 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w276 old_w276 ⟨1, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w276 old_w276 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w276 {r : Nat} (right : Program 3 r) (roots : List (Config 3 3 r)) (el er : Bool)
    {s : Config 3 3 r} (h : Reach (⟨new_w276, right, roots, el, er⟩ : Network 3 3 r) s) :
    Reach (⟨old_w276, right, roots, el, er⟩ : Network 3 3 r) s :=
  reach_refinement ⟨new_w276, right, roots, el, er⟩ ⟨old_w276, right, roots, el, er⟩ sim_w276
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w276l : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.neg (.neg (.read 0))) 1)
  | ⟨1, _⟩ => (.atomicTestWrite (.conj (.disj (.read 0) (.constant false)) (.constant true)) 2 (.neg (.neg (.read 0))) 1 2)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 0) (.read 0)) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w276l : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.neg (.neg (.read 0))) 1)
  | ⟨1, _⟩ => (.branch (.conj (.disj (.read 0) (.constant false)) (.constant true)) 0 2)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 0) (.read 0)) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w276l : LocalSimulation new_w276l old_w276l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w276l old_w276l ⟨0, by decide⟩ from learned_0_general _ _ 0 2 (.neg (.neg (.read 0))) 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w276l old_w276l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.conj (.disj (.read 0) (.constant false)) (.constant true)) 2 (.neg (.neg (.read 0))) 1 2 0 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w276l old_w276l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.conj (.read 0) (.read 0)) 2 rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w276l {r : Nat} (right : Program 3 r) (roots : List (Config 3 3 r)) (el er : Bool)
    {s : Config 3 3 r} (h : Reach (⟨new_w276l, right, roots, el, er⟩ : Network 3 3 r) s) :
    Reach (⟨old_w276l, right, roots, el, er⟩ : Network 3 3 r) s :=
  reach_refinement ⟨new_w276l, right, roots, el, er⟩ ⟨old_w276l, right, roots, el, er⟩ sim_w276l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w279 : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.read 0) 4)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨4, _⟩ => .halt
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w279 : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant true) 3 2)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.read 0) 4)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨4, _⟩ => .halt
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w279 : LocalSimulation new_w279 old_w279 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w279 old_w279 ⟨0, by decide⟩ from pc_constbranch _ _ _ _ _ rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w279 old_w279 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w279 old_w279 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w279 old_w279 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w279 old_w279 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w279 {r : Nat} (right : Program 1 r) (roots : List (Config 1 5 r)) (el er : Bool)
    {s : Config 1 5 r} (h : Reach (⟨new_w279, right, roots, el, er⟩ : Network 1 5 r) s) :
    Reach (⟨old_w279, right, roots, el, er⟩ : Network 1 5 r) s :=
  reach_refinement ⟨new_w279, right, roots, el, er⟩ ⟨old_w279, right, roots, el, er⟩ sim_w279
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w279l : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.read 0) 4)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨4, _⟩ => .halt
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w279l : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant true) 3 2)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.read 0) 4)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨4, _⟩ => .halt
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w279l : LocalSimulation new_w279l old_w279l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w279l old_w279l ⟨0, by decide⟩ from checkPc_sound _ _ _ 10 (by decide))
    | ⟨1, _⟩ => (show PcSim new_w279l old_w279l ⟨1, by decide⟩ from learned_4_general _ _ 1 rfl)
    | ⟨2, _⟩ => (show PcSim new_w279l old_w279l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.read 0) 4 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w279l old_w279l ⟨3, by decide⟩ from learned_2_general _ _ 3 1 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w279l old_w279l ⟨4, by decide⟩ from learned_4_general _ _ 4 rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w279l {r : Nat} (right : Program 1 r) (roots : List (Config 1 5 r)) (el er : Bool)
    {s : Config 1 5 r} (h : Reach (⟨new_w279l, right, roots, el, er⟩ : Network 1 5 r) s) :
    Reach (⟨old_w279l, right, roots, el, er⟩ : Network 1 5 r) s :=
  reach_refinement ⟨new_w279l, right, roots, el, er⟩ ⟨old_w279l, right, roots, el, er⟩ sim_w279l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w280 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.neg (.read 0)) (.conj (.read 2) (.read 2))) 5 1)
  | ⟨1, _⟩ => (.branch (.neg (.conj (.read 0) (.constant true))) 2 2)
  | ⟨2, _⟩ => (.write 1 (.disj (.conj (.read 0) (.read 1)) (.neg (.read 0))) 2)
  | ⟨3, _⟩ => (.write 2 (.read 0) 7)
  | ⟨4, _⟩ => (.atomicTestWrite (.disj (.disj (.constant true) (.read 2)) (.disj (.read 2) (.read 1))) 2 (.disj (.neg (.read 2)) (.conj (.read 0) (.read 1))) 3 3)
  | ⟨5, _⟩ => (.jump 2)
  | ⟨6, _⟩ => (.branch (.read 2) 4 5)
  | ⟨7, _⟩ => (.write 2 (.disj (.neg (.read 2)) (.conj (.read 0) (.read 1))) 3)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w280 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.neg (.read 0)) (.conj (.read 2) (.read 2))) 5 1)
  | ⟨1, _⟩ => (.branch (.neg (.conj (.read 0) (.constant true))) 2 2)
  | ⟨2, _⟩ => (.write 1 (.disj (.conj (.read 0) (.read 1)) (.neg (.read 0))) 2)
  | ⟨3, _⟩ => (.write 2 (.read 0) 7)
  | ⟨4, _⟩ => (.branch (.disj (.disj (.constant true) (.read 2)) (.disj (.read 2) (.read 1))) 7 3)
  | ⟨5, _⟩ => (.jump 2)
  | ⟨6, _⟩ => (.branch (.read 2) 4 5)
  | ⟨7, _⟩ => (.write 2 (.disj (.neg (.read 2)) (.conj (.read 0) (.read 1))) 3)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w280 : LocalSimulation new_w280 old_w280 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w280 old_w280 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w280 old_w280 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w280 old_w280 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w280 old_w280 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w280 old_w280 ⟨4, by decide⟩ from pc_fuse _ _ _ 7 _ _ _ _ _ rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w280 old_w280 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w280 old_w280 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w280 old_w280 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w280 {r : Nat} (right : Program 3 r) (roots : List (Config 3 8 r)) (el er : Bool)
    {s : Config 3 8 r} (h : Reach (⟨new_w280, right, roots, el, er⟩ : Network 3 8 r) s) :
    Reach (⟨old_w280, right, roots, el, er⟩ : Network 3 8 r) s :=
  reach_refinement ⟨new_w280, right, roots, el, er⟩ ⟨old_w280, right, roots, el, er⟩ sim_w280
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w280l : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.neg (.read 0)) (.conj (.read 2) (.read 2))) 5 1)
  | ⟨1, _⟩ => (.branch (.neg (.conj (.read 0) (.constant true))) 2 2)
  | ⟨2, _⟩ => (.write 1 (.disj (.conj (.read 0) (.read 1)) (.neg (.read 0))) 2)
  | ⟨3, _⟩ => (.write 2 (.read 0) 7)
  | ⟨4, _⟩ => (.atomicTestWrite (.disj (.disj (.constant true) (.read 2)) (.disj (.read 2) (.read 1))) 2 (.disj (.neg (.read 2)) (.conj (.read 0) (.read 1))) 3 3)
  | ⟨5, _⟩ => (.jump 2)
  | ⟨6, _⟩ => (.branch (.read 2) 4 5)
  | ⟨7, _⟩ => (.write 2 (.disj (.neg (.read 2)) (.conj (.read 0) (.read 1))) 3)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w280l : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.neg (.read 0)) (.conj (.read 2) (.read 2))) 5 1)
  | ⟨1, _⟩ => (.branch (.neg (.conj (.read 0) (.constant true))) 2 2)
  | ⟨2, _⟩ => (.write 1 (.disj (.conj (.read 0) (.read 1)) (.neg (.read 0))) 2)
  | ⟨3, _⟩ => (.write 2 (.read 0) 7)
  | ⟨4, _⟩ => (.branch (.disj (.disj (.constant true) (.read 2)) (.disj (.read 2) (.read 1))) 7 3)
  | ⟨5, _⟩ => (.jump 2)
  | ⟨6, _⟩ => (.branch (.read 2) 4 5)
  | ⟨7, _⟩ => (.write 2 (.disj (.neg (.read 2)) (.conj (.read 0) (.read 1))) 3)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w280l : LocalSimulation new_w280l old_w280l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w280l old_w280l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.disj (.neg (.read 0)) (.conj (.read 2) (.read 2))) 5 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w280l old_w280l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.neg (.conj (.read 0) (.constant true))) 2 2 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w280l old_w280l ⟨2, by decide⟩ from learned_0_general _ _ 2 1 (.disj (.conj (.read 0) (.read 1)) (.neg (.read 0))) 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w280l old_w280l ⟨3, by decide⟩ from learned_0_general _ _ 3 2 (.read 0) 7 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w280l old_w280l ⟨4, by decide⟩ from learned_3_general _ _ 4 (.disj (.disj (.constant true) (.read 2)) (.disj (.read 2) (.read 1))) 2 (.disj (.neg (.read 2)) (.conj (.read 0) (.read 1))) 3 3 7 rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w280l old_w280l ⟨5, by decide⟩ from learned_2_general _ _ 5 2 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w280l old_w280l ⟨6, by decide⟩ from learned_1_general _ _ 6 (.read 2) 4 5 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w280l old_w280l ⟨7, by decide⟩ from learned_0_general _ _ 7 2 (.disj (.neg (.read 2)) (.conj (.read 0) (.read 1))) 3 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w280l {r : Nat} (right : Program 3 r) (roots : List (Config 3 8 r)) (el er : Bool)
    {s : Config 3 8 r} (h : Reach (⟨new_w280l, right, roots, el, er⟩ : Network 3 8 r) s) :
    Reach (⟨old_w280l, right, roots, el, er⟩ : Network 3 8 r) s :=
  reach_refinement ⟨new_w280l, right, roots, el, er⟩ ⟨old_w280l, right, roots, el, er⟩ sim_w280l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w281 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.constant false) 2)
  | ⟨1, _⟩ => (.branch (.read 2) 0 1)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 1) 2 (.constant false) 2 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w281 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.constant false) 2)
  | ⟨1, _⟩ => (.branch (.read 2) 0 1)
  | ⟨2, _⟩ => (.branch (.read 1) 0 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w281 : LocalSimulation new_w281 old_w281 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w281 old_w281 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w281 old_w281 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w281 old_w281 ⟨2, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w281 {r : Nat} (right : Program 3 r) (roots : List (Config 3 3 r)) (el er : Bool)
    {s : Config 3 3 r} (h : Reach (⟨new_w281, right, roots, el, er⟩ : Network 3 3 r) s) :
    Reach (⟨old_w281, right, roots, el, er⟩ : Network 3 3 r) s :=
  reach_refinement ⟨new_w281, right, roots, el, er⟩ ⟨old_w281, right, roots, el, er⟩ sim_w281
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w281l : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.constant false) 2)
  | ⟨1, _⟩ => (.branch (.read 2) 0 1)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 1) 2 (.constant false) 2 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w281l : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.constant false) 2)
  | ⟨1, _⟩ => (.branch (.read 2) 0 1)
  | ⟨2, _⟩ => (.branch (.read 1) 0 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w281l : LocalSimulation new_w281l old_w281l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w281l old_w281l ⟨0, by decide⟩ from learned_0_general _ _ 0 2 (.constant false) 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w281l old_w281l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.read 2) 0 1 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w281l old_w281l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.read 1) 2 (.constant false) 2 0 0 rfl rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w281l {r : Nat} (right : Program 3 r) (roots : List (Config 3 3 r)) (el er : Bool)
    {s : Config 3 3 r} (h : Reach (⟨new_w281l, right, roots, el, er⟩ : Network 3 3 r) s) :
    Reach (⟨old_w281l, right, roots, el, er⟩ : Network 3 3 r) s :=
  reach_refinement ⟨new_w281l, right, roots, el, er⟩ ⟨old_w281l, right, roots, el, er⟩ sim_w281l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w282 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 4)
  | ⟨1, _⟩ => (.write 0 (.read 0) 4)
  | ⟨2, _⟩ => (.jump 7)
  | ⟨3, _⟩ => (.branch (.constant false) 7 3)
  | ⟨4, _⟩ => (.write 0 (.read 0) 1)
  | ⟨5, _⟩ => (.branch (.read 0) 4 7)
  | ⟨6, _⟩ => (.atomicTestWrite (.read 0) 0 (.read 0) 4 5)
  | ⟨7, _⟩ => (.jump 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w282 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 7)
  | ⟨1, _⟩ => (.write 0 (.read 0) 4)
  | ⟨2, _⟩ => (.jump 7)
  | ⟨3, _⟩ => (.branch (.constant false) 7 3)
  | ⟨4, _⟩ => (.write 0 (.read 0) 1)
  | ⟨5, _⟩ => (.branch (.read 0) 4 7)
  | ⟨6, _⟩ => (.branch (.read 0) 1 5)
  | ⟨7, _⟩ => (.jump 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w282 : LocalSimulation new_w282 old_w282 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w282 old_w282 ⟨0, by decide⟩ from pc_thread _ _ _ 7 _ rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w282 old_w282 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w282 old_w282 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w282 old_w282 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w282 old_w282 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w282 old_w282 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w282 old_w282 ⟨6, by decide⟩ from pc_fuse _ _ _ 1 _ _ _ _ _ rfl rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w282 old_w282 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w282 {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w282, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w282, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w282, right, roots, el, er⟩ ⟨old_w282, right, roots, el, er⟩ sim_w282
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w282l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 4)
  | ⟨1, _⟩ => (.write 0 (.read 0) 4)
  | ⟨2, _⟩ => (.jump 7)
  | ⟨3, _⟩ => (.branch (.constant false) 7 3)
  | ⟨4, _⟩ => (.write 0 (.read 0) 1)
  | ⟨5, _⟩ => (.branch (.read 0) 4 7)
  | ⟨6, _⟩ => (.atomicTestWrite (.read 0) 0 (.read 0) 4 5)
  | ⟨7, _⟩ => (.jump 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w282l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 7)
  | ⟨1, _⟩ => (.write 0 (.read 0) 4)
  | ⟨2, _⟩ => (.jump 7)
  | ⟨3, _⟩ => (.branch (.constant false) 7 3)
  | ⟨4, _⟩ => (.write 0 (.read 0) 1)
  | ⟨5, _⟩ => (.branch (.read 0) 4 7)
  | ⟨6, _⟩ => (.branch (.read 0) 1 5)
  | ⟨7, _⟩ => (.jump 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w282l : LocalSimulation new_w282l old_w282l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w282l old_w282l ⟨0, by decide⟩ from learned_14_general _ _ 0 4 7 rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w282l old_w282l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.read 0) 4 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w282l old_w282l ⟨2, by decide⟩ from learned_2_general _ _ 2 7 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w282l old_w282l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.constant false) 7 3 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w282l old_w282l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.read 0) 1 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w282l old_w282l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.read 0) 4 7 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w282l old_w282l ⟨6, by decide⟩ from learned_3_general _ _ 6 (.read 0) 0 (.read 0) 4 5 1 rfl rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w282l old_w282l ⟨7, by decide⟩ from learned_2_general _ _ 7 4 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w282l {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w282l, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w282l, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w282l, right, roots, el, er⟩ ⟨old_w282l, right, roots, el, er⟩ sim_w282l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w283 : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.disj (.read 0) (.read 0)) 0 (.conj (.read 0) (.disj (.constant true) (.read 0))) 4 2)
  | ⟨1, _⟩ => (.write 0 (.disj (.neg (.read 0)) (.neg (.read 0))) 2)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 0)
  | ⟨4, _⟩ => (.write 0 (.conj (.read 0) (.disj (.constant true) (.read 0))) 4)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w283 : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.read 0) (.read 0)) 4 2)
  | ⟨1, _⟩ => (.write 0 (.disj (.neg (.read 0)) (.neg (.read 0))) 2)
  | ⟨2, _⟩ => (.jump 1)
  | ⟨3, _⟩ => (.write 0 (.read 0) 0)
  | ⟨4, _⟩ => (.write 0 (.conj (.read 0) (.disj (.constant true) (.read 0))) 4)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w283 : LocalSimulation new_w283 old_w283 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w283 old_w283 ⟨0, by decide⟩ from pc_fuse _ _ _ 4 _ _ _ _ _ rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w283 old_w283 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w283 old_w283 ⟨2, by decide⟩ from checkPc_sound _ _ _ 10 (by decide))
    | ⟨3, _⟩ => (show PcSim new_w283 old_w283 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w283 old_w283 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w283 {r : Nat} (right : Program 1 r) (roots : List (Config 1 5 r)) (el er : Bool)
    {s : Config 1 5 r} (h : Reach (⟨new_w283, right, roots, el, er⟩ : Network 1 5 r) s) :
    Reach (⟨old_w283, right, roots, el, er⟩ : Network 1 5 r) s :=
  reach_refinement ⟨new_w283, right, roots, el, er⟩ ⟨old_w283, right, roots, el, er⟩ sim_w283
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w283l : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.disj (.read 0) (.read 0)) 0 (.conj (.read 0) (.disj (.constant true) (.read 0))) 4 2)
  | ⟨1, _⟩ => (.write 0 (.disj (.neg (.read 0)) (.neg (.read 0))) 2)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 0)
  | ⟨4, _⟩ => (.write 0 (.conj (.read 0) (.disj (.constant true) (.read 0))) 4)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w283l : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.read 0) (.read 0)) 4 2)
  | ⟨1, _⟩ => (.write 0 (.disj (.neg (.read 0)) (.neg (.read 0))) 2)
  | ⟨2, _⟩ => (.jump 1)
  | ⟨3, _⟩ => (.write 0 (.read 0) 0)
  | ⟨4, _⟩ => (.write 0 (.conj (.read 0) (.disj (.constant true) (.read 0))) 4)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w283l : LocalSimulation new_w283l old_w283l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w283l old_w283l ⟨0, by decide⟩ from learned_3_general _ _ 0 (.disj (.read 0) (.read 0)) 0 (.conj (.read 0) (.disj (.constant true) (.read 0))) 4 2 4 rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w283l old_w283l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.disj (.neg (.read 0)) (.neg (.read 0))) 2 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w283l old_w283l ⟨2, by decide⟩ from learned_5_general _ _ 2 rfl)
    | ⟨3, _⟩ => (show PcSim new_w283l old_w283l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.read 0) 0 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w283l old_w283l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.conj (.read 0) (.disj (.constant true) (.read 0))) 4 rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w283l {r : Nat} (right : Program 1 r) (roots : List (Config 1 5 r)) (el er : Bool)
    {s : Config 1 5 r} (h : Reach (⟨new_w283l, right, roots, el, er⟩ : Network 1 5 r) s) :
    Reach (⟨old_w283l, right, roots, el, er⟩ : Network 1 5 r) s :=
  reach_refinement ⟨new_w283l, right, roots, el, er⟩ ⟨old_w283l, right, roots, el, er⟩ sim_w283l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w286 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 0)
  | ⟨1, _⟩ => (.write 0 (.constant false) 3)
  | ⟨2, _⟩ => (.write 0 (.read 0) 1)
  | ⟨3, _⟩ => (.branch (.neg (.read 0)) 5 6)
  | ⟨4, _⟩ => (.jump 4)
  | ⟨5, _⟩ => (.jump 6)
  | ⟨6, _⟩ => (.jump 4)
  | ⟨7, _⟩ => (.write 0 (.conj (.neg (.read 0)) (.read 0)) 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w286 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 0)
  | ⟨1, _⟩ => (.write 0 (.constant false) 3)
  | ⟨2, _⟩ => (.write 0 (.read 0) 1)
  | ⟨3, _⟩ => (.branch (.neg (.read 0)) 5 6)
  | ⟨4, _⟩ => (.jump 4)
  | ⟨5, _⟩ => (.jump 6)
  | ⟨6, _⟩ => (.jump 4)
  | ⟨7, _⟩ => (.write 0 (.conj (.neg (.read 0)) (.read 0)) 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w286 : LocalSimulation new_w286 old_w286 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w286 old_w286 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w286 old_w286 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w286 old_w286 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w286 old_w286 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w286 old_w286 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w286 old_w286 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w286 old_w286 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w286 old_w286 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w286 {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w286, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w286, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w286, right, roots, el, er⟩ ⟨old_w286, right, roots, el, er⟩ sim_w286
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w286l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 0)
  | ⟨1, _⟩ => (.write 0 (.constant false) 3)
  | ⟨2, _⟩ => (.write 0 (.read 0) 1)
  | ⟨3, _⟩ => (.branch (.neg (.read 0)) 5 6)
  | ⟨4, _⟩ => (.jump 4)
  | ⟨5, _⟩ => (.jump 6)
  | ⟨6, _⟩ => (.jump 4)
  | ⟨7, _⟩ => (.write 0 (.conj (.neg (.read 0)) (.read 0)) 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w286l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 0)
  | ⟨1, _⟩ => (.write 0 (.constant false) 3)
  | ⟨2, _⟩ => (.write 0 (.read 0) 1)
  | ⟨3, _⟩ => (.branch (.neg (.read 0)) 5 6)
  | ⟨4, _⟩ => (.jump 4)
  | ⟨5, _⟩ => (.jump 6)
  | ⟨6, _⟩ => (.jump 4)
  | ⟨7, _⟩ => (.write 0 (.conj (.neg (.read 0)) (.read 0)) 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w286l : LocalSimulation new_w286l old_w286l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w286l old_w286l ⟨0, by decide⟩ from learned_2_general _ _ 0 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w286l old_w286l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.constant false) 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w286l old_w286l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.read 0) 1 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w286l old_w286l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.neg (.read 0)) 5 6 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w286l old_w286l ⟨4, by decide⟩ from learned_2_general _ _ 4 4 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w286l old_w286l ⟨5, by decide⟩ from learned_2_general _ _ 5 6 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w286l old_w286l ⟨6, by decide⟩ from learned_2_general _ _ 6 4 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w286l old_w286l ⟨7, by decide⟩ from learned_0_general _ _ 7 0 (.conj (.neg (.read 0)) (.read 0)) 2 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w286l {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w286l, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w286l, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w286l, right, roots, el, er⟩ ⟨old_w286l, right, roots, el, er⟩ sim_w286l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w287 : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 1 5)
  | ⟨1, _⟩ => (.branch (.conj (.read 1) (.conj (.read 0) (.read 1))) 1 3)
  | ⟨2, _⟩ => (.atomicTestWrite (.constant true) 1 (.neg (.read 1)) 2 0)
  | ⟨3, _⟩ => (.branch (.neg (.read 1)) 1 4)
  | ⟨4, _⟩ => (.write 0 (.neg (.neg (.read 0))) 5)
  | ⟨5, _⟩ => (.write 1 (.neg (.read 1)) 2)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w287 : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 1 5)
  | ⟨1, _⟩ => (.branch (.conj (.read 1) (.conj (.read 0) (.read 1))) 1 3)
  | ⟨2, _⟩ => (.branch (.constant true) 5 0)
  | ⟨3, _⟩ => (.branch (.neg (.read 1)) 4 1)
  | ⟨4, _⟩ => (.write 0 (.neg (.neg (.read 0))) 5)
  | ⟨5, _⟩ => (.write 1 (.neg (.read 1)) 2)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def part_w287 : Program 2 1 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.constant true) 0)
  | ⟨n + 1, h⟩ => absurd h (by omega)

def netN_w287 : Network 2 6 1 := ⟨new_w287, part_w287, [⟨0, 0, 0⟩], true, true⟩
def netO_w287 : Network 2 6 1 := ⟨old_w287, part_w287, [⟨0, 0, 0⟩], true, true⟩
def reachO_w287 : List (Config 2 6 1) := [⟨0, 0, 0⟩, ⟨0, 0, 2⟩, ⟨1, 0, 2⟩, ⟨2, 0, 0⟩, ⟨2, 0, 2⟩, ⟨3, 0, 2⟩, ⟨5, 0, 0⟩, ⟨5, 0, 2⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w287 :
    Reach netN_w287 (⟨4, 0, 2⟩ : Config 2 6 1) ∧
      ¬ Reach netO_w287 (⟨4, 0, 2⟩ : Config 2 6 1) :=
  ⟨reach_of_trace netN_w287 [⟨0, 0, 0⟩, ⟨0, 0, 2⟩, ⟨1, 0, 2⟩, ⟨3, 0, 2⟩, ⟨4, 0, 2⟩] _ (by decide),
   unreach_of_check netO_w287 reachO_w287 _ (by decide)⟩

def new_w288 : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.constant true)) 2)
  | ⟨1, _⟩ => (.jump 1)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.atomicTestWrite (.constant true) 0 (.constant true) 2 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w288 : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.constant true) 2)
  | ⟨1, _⟩ => (.jump 1)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.branch (.constant true) 0 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def part_w288 : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.constant true)) 2)
  | ⟨1, _⟩ => (.jump 1)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.atomicTestWrite (.constant true) 0 (.constant true) 2 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def netN_w288 : Network 1 4 4 := ⟨new_w288, part_w288, [⟨0, 0, 0⟩], true, true⟩
def netO_w288 : Network 1 4 4 := ⟨old_w288, part_w288, [⟨0, 0, 0⟩], true, true⟩
def reachO_w288 : List (Config 1 4 4) := [⟨0, 0, 0⟩, ⟨0, 2, 0⟩, ⟨2, 0, 1⟩, ⟨2, 2, 0⟩, ⟨2, 2, 1⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w288 :
    Reach netN_w288 (⟨2, 0, 0⟩ : Config 1 4 4) ∧
      ¬ Reach netO_w288 (⟨2, 0, 0⟩ : Config 1 4 4) :=
  ⟨reach_of_trace netN_w288 [⟨0, 0, 0⟩, ⟨2, 0, 0⟩] _ (by decide),
   unreach_of_check netO_w288 reachO_w288 _ (by decide)⟩

def new_w292 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.neg (.read 1))) 0 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.read 0) 3)
  | ⟨3, _⟩ => (.atomicTestWrite (.disj (.neg (.read 1)) (.neg (.read 0))) 0 (.read 0) 3 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w292 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.neg (.read 1))) 0 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.read 0) 3)
  | ⟨3, _⟩ => (.branch (.disj (.neg (.read 1)) (.neg (.read 0))) 2 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w292 : LocalSimulation new_w292 old_w292 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w292 old_w292 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w292 old_w292 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w292 old_w292 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w292 old_w292 ⟨3, by decide⟩ from pc_fuse _ _ _ 2 _ _ _ _ _ rfl rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w292 {r : Nat} (right : Program 2 r) (roots : List (Config 2 4 r)) (el er : Bool)
    {s : Config 2 4 r} (h : Reach (⟨new_w292, right, roots, el, er⟩ : Network 2 4 r) s) :
    Reach (⟨old_w292, right, roots, el, er⟩ : Network 2 4 r) s :=
  reach_refinement ⟨new_w292, right, roots, el, er⟩ ⟨old_w292, right, roots, el, er⟩ sim_w292
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w292l : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.neg (.read 1))) 0 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.read 0) 3)
  | ⟨3, _⟩ => (.atomicTestWrite (.disj (.neg (.read 1)) (.neg (.read 0))) 0 (.read 0) 3 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w292l : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.neg (.read 1))) 0 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.read 0) 3)
  | ⟨3, _⟩ => (.branch (.disj (.neg (.read 1)) (.neg (.read 0))) 2 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w292l : LocalSimulation new_w292l old_w292l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w292l old_w292l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.neg (.neg (.read 1))) 0 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w292l old_w292l ⟨1, by decide⟩ from learned_4_general _ _ 1 rfl)
    | ⟨2, _⟩ => (show PcSim new_w292l old_w292l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.read 0) 3 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w292l old_w292l ⟨3, by decide⟩ from learned_3_general _ _ 3 (.disj (.neg (.read 1)) (.neg (.read 0))) 0 (.read 0) 3 1 2 rfl rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w292l {r : Nat} (right : Program 2 r) (roots : List (Config 2 4 r)) (el er : Bool)
    {s : Config 2 4 r} (h : Reach (⟨new_w292l, right, roots, el, er⟩ : Network 2 4 r) s) :
    Reach (⟨old_w292l, right, roots, el, er⟩ : Network 2 4 r) s :=
  reach_refinement ⟨new_w292l, right, roots, el, er⟩ ⟨old_w292l, right, roots, el, er⟩ sim_w292l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w293 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.conj (.read 0) (.read 1))) 0 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.jump 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w293 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.conj (.read 0) (.read 1))) 0 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.branch (.constant true) 1 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w293 : LocalSimulation new_w293 old_w293 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w293 old_w293 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w293 old_w293 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w293 old_w293 ⟨2, by decide⟩ from pc_constbranch _ _ _ _ _ rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w293 {r : Nat} (right : Program 2 r) (roots : List (Config 2 3 r)) (el er : Bool)
    {s : Config 2 3 r} (h : Reach (⟨new_w293, right, roots, el, er⟩ : Network 2 3 r) s) :
    Reach (⟨old_w293, right, roots, el, er⟩ : Network 2 3 r) s :=
  reach_refinement ⟨new_w293, right, roots, el, er⟩ ⟨old_w293, right, roots, el, er⟩ sim_w293
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w293l : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.conj (.read 0) (.read 1))) 0 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.jump 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w293l : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.conj (.read 0) (.read 1))) 0 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.branch (.constant true) 1 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w293l : LocalSimulation new_w293l old_w293l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w293l old_w293l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.conj (.conj (.read 0) (.read 0)) (.conj (.read 0) (.read 1))) 0 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w293l old_w293l ⟨1, by decide⟩ from learned_4_general _ _ 1 rfl)
    | ⟨2, _⟩ => (show PcSim new_w293l old_w293l ⟨2, by decide⟩ from checkPc_sound _ _ _ 12 (by decide))
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w293l {r : Nat} (right : Program 2 r) (roots : List (Config 2 3 r)) (el er : Bool)
    {s : Config 2 3 r} (h : Reach (⟨new_w293l, right, roots, el, er⟩ : Network 2 3 r) s) :
    Reach (⟨old_w293l, right, roots, el, er⟩ : Network 2 3 r) s :=
  reach_refinement ⟨new_w293l, right, roots, el, er⟩ ⟨old_w293l, right, roots, el, er⟩ sim_w293l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w297 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.neg (.constant true)) 2)
  | ⟨1, _⟩ => (.write 1 (.read 1) 1)
  | ⟨2, _⟩ => (.branch (.neg (.constant true)) 2 2)
  | ⟨3, _⟩ => (.write 1 (.neg (.conj (.read 0) (.read 0))) 4)
  | ⟨4, _⟩ => (.write 0 (.disj (.read 1) (.read 1)) 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w297 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.neg (.constant true)) 2)
  | ⟨1, _⟩ => (.write 1 (.read 1) 1)
  | ⟨2, _⟩ => (.branch (.neg (.constant true)) 2 2)
  | ⟨3, _⟩ => (.write 1 (.neg (.conj (.read 0) (.read 0))) 4)
  | ⟨4, _⟩ => (.write 0 (.disj (.read 1) (.read 1)) 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w297 : LocalSimulation new_w297 old_w297 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w297 old_w297 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w297 old_w297 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w297 old_w297 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w297 old_w297 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w297 old_w297 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w297 {r : Nat} (right : Program 2 r) (roots : List (Config 2 5 r)) (el er : Bool)
    {s : Config 2 5 r} (h : Reach (⟨new_w297, right, roots, el, er⟩ : Network 2 5 r) s) :
    Reach (⟨old_w297, right, roots, el, er⟩ : Network 2 5 r) s :=
  reach_refinement ⟨new_w297, right, roots, el, er⟩ ⟨old_w297, right, roots, el, er⟩ sim_w297
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w297l : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.neg (.constant true)) 2)
  | ⟨1, _⟩ => (.write 1 (.read 1) 1)
  | ⟨2, _⟩ => (.branch (.neg (.constant true)) 2 2)
  | ⟨3, _⟩ => (.write 1 (.neg (.conj (.read 0) (.read 0))) 4)
  | ⟨4, _⟩ => (.write 0 (.disj (.read 1) (.read 1)) 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w297l : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.neg (.constant true)) 2)
  | ⟨1, _⟩ => (.write 1 (.read 1) 1)
  | ⟨2, _⟩ => (.branch (.neg (.constant true)) 2 2)
  | ⟨3, _⟩ => (.write 1 (.neg (.conj (.read 0) (.read 0))) 4)
  | ⟨4, _⟩ => (.write 0 (.disj (.read 1) (.read 1)) 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w297l : LocalSimulation new_w297l old_w297l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w297l old_w297l ⟨0, by decide⟩ from learned_0_general _ _ 0 1 (.neg (.constant true)) 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w297l old_w297l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.read 1) 1 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w297l old_w297l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.neg (.constant true)) 2 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w297l old_w297l ⟨3, by decide⟩ from learned_0_general _ _ 3 1 (.neg (.conj (.read 0) (.read 0))) 4 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w297l old_w297l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.disj (.read 1) (.read 1)) 3 rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w297l {r : Nat} (right : Program 2 r) (roots : List (Config 2 5 r)) (el er : Bool)
    {s : Config 2 5 r} (h : Reach (⟨new_w297l, right, roots, el, er⟩ : Network 2 5 r) s) :
    Reach (⟨old_w297l, right, roots, el, er⟩ : Network 2 5 r) s :=
  reach_refinement ⟨new_w297l, right, roots, el, er⟩ ⟨old_w297l, right, roots, el, er⟩ sim_w297l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w298 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.branch (.read 1) 2 1)
  | ⟨3, _⟩ => (.jump 4)
  | ⟨4, _⟩ => (.jump 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w298 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => (.branch (.read 1) 2 1)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨4, _⟩ => (.jump 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w298 : LocalSimulation new_w298 old_w298 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w298 old_w298 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w298 old_w298 ⟨1, by decide⟩ from pc_thread _ _ _ 4 _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w298 old_w298 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w298 old_w298 ⟨3, by decide⟩ from pc_thread _ _ _ 1 _ rfl rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w298 old_w298 ⟨4, by decide⟩ from pc_thread _ _ _ 3 _ rfl rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w298 {r : Nat} (right : Program 2 r) (roots : List (Config 2 5 r)) (el er : Bool)
    {s : Config 2 5 r} (h : Reach (⟨new_w298, right, roots, el, er⟩ : Network 2 5 r) s) :
    Reach (⟨old_w298, right, roots, el, er⟩ : Network 2 5 r) s :=
  reach_refinement ⟨new_w298, right, roots, el, er⟩ ⟨old_w298, right, roots, el, er⟩ sim_w298
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w298l : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.branch (.read 1) 2 1)
  | ⟨3, _⟩ => (.jump 4)
  | ⟨4, _⟩ => (.jump 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w298l : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => (.branch (.read 1) 2 1)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨4, _⟩ => (.jump 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w298l : LocalSimulation new_w298l old_w298l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w298l old_w298l ⟨0, by decide⟩ from learned_4_general _ _ 0 rfl)
    | ⟨1, _⟩ => (show PcSim new_w298l old_w298l ⟨1, by decide⟩ from learned_14_general _ _ 1 3 4 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w298l old_w298l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.read 1) 2 1 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w298l old_w298l ⟨3, by decide⟩ from learned_14_general _ _ 3 4 1 rfl rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w298l old_w298l ⟨4, by decide⟩ from learned_14_general _ _ 4 1 3 rfl rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w298l {r : Nat} (right : Program 2 r) (roots : List (Config 2 5 r)) (el er : Bool)
    {s : Config 2 5 r} (h : Reach (⟨new_w298l, right, roots, el, er⟩ : Network 2 5 r) s) :
    Reach (⟨old_w298l, right, roots, el, er⟩ : Network 2 5 r) s :=
  reach_refinement ⟨new_w298l, right, roots, el, er⟩ ⟨old_w298l, right, roots, el, er⟩ sim_w298l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w299 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 4)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 0) 1 (.read 1) 3 1)
  | ⟨2, _⟩ => (.branch (.read 1) 2 1)
  | ⟨3, _⟩ => (.write 0 (.constant true) 5)
  | ⟨4, _⟩ => (.write 0 (.read 0) 3)
  | ⟨5, _⟩ => (.write 1 (.read 1) 3)
  | ⟨6, _⟩ => (.write 1 (.constant false) 3)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w299 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 4)
  | ⟨1, _⟩ => (.branch (.read 0) 5 1)
  | ⟨2, _⟩ => (.branch (.read 1) 2 1)
  | ⟨3, _⟩ => (.write 0 (.constant true) 5)
  | ⟨4, _⟩ => (.write 0 (.read 0) 3)
  | ⟨5, _⟩ => (.write 1 (.read 1) 3)
  | ⟨6, _⟩ => (.write 1 (.constant false) 3)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w299 : LocalSimulation new_w299 old_w299 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w299 old_w299 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w299 old_w299 ⟨1, by decide⟩ from pc_fuse _ _ _ 5 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w299 old_w299 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w299 old_w299 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w299 old_w299 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w299 old_w299 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w299 old_w299 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w299 {r : Nat} (right : Program 2 r) (roots : List (Config 2 7 r)) (el er : Bool)
    {s : Config 2 7 r} (h : Reach (⟨new_w299, right, roots, el, er⟩ : Network 2 7 r) s) :
    Reach (⟨old_w299, right, roots, el, er⟩ : Network 2 7 r) s :=
  reach_refinement ⟨new_w299, right, roots, el, er⟩ ⟨old_w299, right, roots, el, er⟩ sim_w299
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w299l : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 4)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 0) 1 (.read 1) 3 1)
  | ⟨2, _⟩ => (.branch (.read 1) 2 1)
  | ⟨3, _⟩ => (.write 0 (.constant true) 5)
  | ⟨4, _⟩ => (.write 0 (.read 0) 3)
  | ⟨5, _⟩ => (.write 1 (.read 1) 3)
  | ⟨6, _⟩ => (.write 1 (.constant false) 3)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w299l : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 4)
  | ⟨1, _⟩ => (.branch (.read 0) 5 1)
  | ⟨2, _⟩ => (.branch (.read 1) 2 1)
  | ⟨3, _⟩ => (.write 0 (.constant true) 5)
  | ⟨4, _⟩ => (.write 0 (.read 0) 3)
  | ⟨5, _⟩ => (.write 1 (.read 1) 3)
  | ⟨6, _⟩ => (.write 1 (.constant false) 3)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w299l : LocalSimulation new_w299l old_w299l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w299l old_w299l ⟨0, by decide⟩ from learned_2_general _ _ 0 4 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w299l old_w299l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.read 0) 1 (.read 1) 3 1 5 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w299l old_w299l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.read 1) 2 1 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w299l old_w299l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.constant true) 5 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w299l old_w299l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.read 0) 3 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w299l old_w299l ⟨5, by decide⟩ from learned_0_general _ _ 5 1 (.read 1) 3 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w299l old_w299l ⟨6, by decide⟩ from learned_0_general _ _ 6 1 (.constant false) 3 rfl rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w299l {r : Nat} (right : Program 2 r) (roots : List (Config 2 7 r)) (el er : Bool)
    {s : Config 2 7 r} (h : Reach (⟨new_w299l, right, roots, el, er⟩ : Network 2 7 r) s) :
    Reach (⟨old_w299l, right, roots, el, er⟩ : Network 2 7 r) s :=
  reach_refinement ⟨new_w299l, right, roots, el, er⟩ ⟨old_w299l, right, roots, el, er⟩ sim_w299l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w302 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.constant true) 0)
  | ⟨1, _⟩ => (.write 0 (.disj (.neg (.constant false)) (.read 0)) 1)
  | ⟨2, _⟩ => (.write 0 (.read 0) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w302 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant true) 1 1)
  | ⟨1, _⟩ => (.write 0 (.disj (.neg (.constant false)) (.read 0)) 1)
  | ⟨2, _⟩ => (.write 0 (.read 0) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def part_w302 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.constant true) 1 1)
  | ⟨1, _⟩ => (.write 0 (.disj (.neg (.constant false)) (.read 0)) 1)
  | ⟨2, _⟩ => (.write 0 (.read 0) 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def netN_w302 : Network 2 3 3 := ⟨new_w302, part_w302, [⟨0, 0, 0⟩], true, true⟩
def netO_w302 : Network 2 3 3 := ⟨old_w302, part_w302, [⟨0, 0, 0⟩], true, true⟩
def reachO_w302 : List (Config 2 3 3) := [⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w302 :
    Reach netN_w302 (⟨0, 0, 1⟩ : Config 2 3 3) ∧
      ¬ Reach netO_w302 (⟨0, 0, 1⟩ : Config 2 3 3) :=
  ⟨reach_of_trace netN_w302 [⟨0, 0, 0⟩, ⟨0, 0, 1⟩] _ (by decide),
   unreach_of_check netO_w302 reachO_w302 _ (by decide)⟩

def new_w304 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.disj (.read 0) (.read 0)) 2 (.conj (.neg (.read 1)) (.read 2)) 1 1)
  | ⟨1, _⟩ => (.write 2 (.neg (.conj (.neg (.read 1)) (.read 2))) 1)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w304 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.read 0) (.read 0)) 1 1)
  | ⟨1, _⟩ => (.write 2 (.conj (.neg (.read 1)) (.read 2)) 1)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def part_w304 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.disj (.read 0) (.read 0)) 2 (.conj (.neg (.read 1)) (.read 2)) 1 1)
  | ⟨1, _⟩ => (.write 2 (.neg (.conj (.neg (.read 1)) (.read 2))) 1)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def netN_w304 : Network 3 3 3 := ⟨new_w304, part_w304, [⟨0, 0, 0⟩], true, true⟩
def netO_w304 : Network 3 3 3 := ⟨old_w304, part_w304, [⟨0, 0, 0⟩], true, true⟩
def reachO_w304 : List (Config 3 3 3) := [⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 1, 4⟩, ⟨1, 0, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 4⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w304 :
    Reach netN_w304 (⟨1, 0, 4⟩ : Config 3 3 3) ∧
      ¬ Reach netO_w304 (⟨1, 0, 4⟩ : Config 3 3 3) :=
  ⟨reach_of_trace netN_w304 [⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 4⟩] _ (by decide),
   unreach_of_check netO_w304 reachO_w304 _ (by decide)⟩

def new_w305 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 1) 2)
  | ⟨1, _⟩ => (.write 1 (.disj (.disj (.constant false) (.read 1)) (.neg (.constant false))) 4)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 1) 1 (.read 1) 2 4)
  | ⟨3, _⟩ => (.branch (.conj (.read 0) (.read 0)) 2 1)
  | ⟨4, _⟩ => (.branch (.neg (.read 1)) 1 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w305 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 1) 2)
  | ⟨1, _⟩ => (.write 1 (.disj (.disj (.constant false) (.read 1)) (.neg (.constant false))) 4)
  | ⟨2, _⟩ => (.branch (.read 1) 0 4)
  | ⟨3, _⟩ => (.branch (.conj (.read 0) (.read 0)) 2 1)
  | ⟨4, _⟩ => (.branch (.neg (.read 1)) 1 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w305 : LocalSimulation new_w305 old_w305 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w305 old_w305 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w305 old_w305 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w305 old_w305 ⟨2, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w305 old_w305 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w305 old_w305 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w305 {r : Nat} (right : Program 2 r) (roots : List (Config 2 5 r)) (el er : Bool)
    {s : Config 2 5 r} (h : Reach (⟨new_w305, right, roots, el, er⟩ : Network 2 5 r) s) :
    Reach (⟨old_w305, right, roots, el, er⟩ : Network 2 5 r) s :=
  reach_refinement ⟨new_w305, right, roots, el, er⟩ ⟨old_w305, right, roots, el, er⟩ sim_w305
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w305l : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 1) 2)
  | ⟨1, _⟩ => (.write 1 (.disj (.disj (.constant false) (.read 1)) (.neg (.constant false))) 4)
  | ⟨2, _⟩ => (.atomicTestWrite (.read 1) 1 (.read 1) 2 4)
  | ⟨3, _⟩ => (.branch (.conj (.read 0) (.read 0)) 2 1)
  | ⟨4, _⟩ => (.branch (.neg (.read 1)) 1 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w305l : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 1) 2)
  | ⟨1, _⟩ => (.write 1 (.disj (.disj (.constant false) (.read 1)) (.neg (.constant false))) 4)
  | ⟨2, _⟩ => (.branch (.read 1) 0 4)
  | ⟨3, _⟩ => (.branch (.conj (.read 0) (.read 0)) 2 1)
  | ⟨4, _⟩ => (.branch (.neg (.read 1)) 1 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w305l : LocalSimulation new_w305l old_w305l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w305l old_w305l ⟨0, by decide⟩ from learned_0_general _ _ 0 1 (.read 1) 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w305l old_w305l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.disj (.disj (.constant false) (.read 1)) (.neg (.constant false))) 4 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w305l old_w305l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.read 1) 1 (.read 1) 2 4 0 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w305l old_w305l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.conj (.read 0) (.read 0)) 2 1 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w305l old_w305l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.neg (.read 1)) 1 1 rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w305l {r : Nat} (right : Program 2 r) (roots : List (Config 2 5 r)) (el er : Bool)
    {s : Config 2 5 r} (h : Reach (⟨new_w305l, right, roots, el, er⟩ : Network 2 5 r) s) :
    Reach (⟨old_w305l, right, roots, el, er⟩ : Network 2 5 r) s :=
  reach_refinement ⟨new_w305l, right, roots, el, er⟩ ⟨old_w305l, right, roots, el, er⟩ sim_w305l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w306 : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.disj (.read 0) (.constant true)) (.conj (.read 0) (.read 0))) 2 0)
  | ⟨1, _⟩ => (.write 0 (.read 0) 0)
  | ⟨2, _⟩ => (.write 0 (.neg (.constant false)) 1)
  | ⟨3, _⟩ => (.branch (.disj (.neg (.constant true)) (.read 0)) 0 4)
  | ⟨4, _⟩ => (.branch (.neg (.read 0)) 3 4)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w306 : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.disj (.read 0) (.constant true)) (.conj (.read 0) (.read 0))) 2 0)
  | ⟨1, _⟩ => (.write 0 (.read 0) 0)
  | ⟨2, _⟩ => (.write 0 (.neg (.constant false)) 1)
  | ⟨3, _⟩ => (.branch (.disj (.neg (.constant true)) (.read 0)) 0 4)
  | ⟨4, _⟩ => (.branch (.neg (.read 0)) 3 4)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w306 : LocalSimulation new_w306 old_w306 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w306 old_w306 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w306 old_w306 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w306 old_w306 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w306 old_w306 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w306 old_w306 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w306 {r : Nat} (right : Program 1 r) (roots : List (Config 1 5 r)) (el er : Bool)
    {s : Config 1 5 r} (h : Reach (⟨new_w306, right, roots, el, er⟩ : Network 1 5 r) s) :
    Reach (⟨old_w306, right, roots, el, er⟩ : Network 1 5 r) s :=
  reach_refinement ⟨new_w306, right, roots, el, er⟩ ⟨old_w306, right, roots, el, er⟩ sim_w306
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w306l : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.disj (.read 0) (.constant true)) (.conj (.read 0) (.read 0))) 2 0)
  | ⟨1, _⟩ => (.write 0 (.read 0) 0)
  | ⟨2, _⟩ => (.write 0 (.neg (.constant false)) 1)
  | ⟨3, _⟩ => (.branch (.disj (.neg (.constant true)) (.read 0)) 0 4)
  | ⟨4, _⟩ => (.branch (.neg (.read 0)) 3 4)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w306l : Program 1 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.disj (.read 0) (.constant true)) (.conj (.read 0) (.read 0))) 2 0)
  | ⟨1, _⟩ => (.write 0 (.read 0) 0)
  | ⟨2, _⟩ => (.write 0 (.neg (.constant false)) 1)
  | ⟨3, _⟩ => (.branch (.disj (.neg (.constant true)) (.read 0)) 0 4)
  | ⟨4, _⟩ => (.branch (.neg (.read 0)) 3 4)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w306l : LocalSimulation new_w306l old_w306l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w306l old_w306l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.conj (.disj (.read 0) (.constant true)) (.conj (.read 0) (.read 0))) 2 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w306l old_w306l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.read 0) 0 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w306l old_w306l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.neg (.constant false)) 1 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w306l old_w306l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.disj (.neg (.constant true)) (.read 0)) 0 4 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w306l old_w306l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.neg (.read 0)) 3 4 rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w306l {r : Nat} (right : Program 1 r) (roots : List (Config 1 5 r)) (el er : Bool)
    {s : Config 1 5 r} (h : Reach (⟨new_w306l, right, roots, el, er⟩ : Network 1 5 r) s) :
    Reach (⟨old_w306l, right, roots, el, er⟩ : Network 1 5 r) s :=
  reach_refinement ⟨new_w306l, right, roots, el, er⟩ ⟨old_w306l, right, roots, el, er⟩ sim_w306l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w309 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.neg (.read 0))) 2 1)
  | ⟨1, _⟩ => (.branch (.constant false) 1 2)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w309 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.neg (.read 0))) 2 1)
  | ⟨1, _⟩ => (.branch (.constant false) 1 2)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w309 : LocalSimulation new_w309 old_w309 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w309 old_w309 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w309 old_w309 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w309 old_w309 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w309 {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w309, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w309, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w309, right, roots, el, er⟩ ⟨old_w309, right, roots, el, er⟩ sim_w309
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w309l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.neg (.read 0))) 2 1)
  | ⟨1, _⟩ => (.branch (.constant false) 1 2)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w309l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.neg (.read 0))) 2 1)
  | ⟨1, _⟩ => (.branch (.constant false) 1 2)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w309l : LocalSimulation new_w309l old_w309l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w309l old_w309l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.neg (.neg (.read 0))) 2 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w309l old_w309l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.constant false) 1 2 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w309l old_w309l ⟨2, by decide⟩ from learned_2_general _ _ 2 2 rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w309l {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w309l, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w309l, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w309l, right, roots, el, er⟩ ⟨old_w309l, right, roots, el, er⟩ sim_w309l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w310 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.disj (.neg (.read 0)) (.neg (.read 0))) 3)
  | ⟨1, _⟩ => (.write 0 (.disj (.read 0) (.neg (.read 0))) 3)
  | ⟨2, _⟩ => (.branch (.read 0) 2 5)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.branch (.read 0) 5 0)
  | ⟨5, _⟩ => (.branch (.disj (.neg (.read 0)) (.neg (.read 0))) 0 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w310 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.disj (.neg (.read 0)) (.neg (.read 0))) 3)
  | ⟨1, _⟩ => (.write 0 (.disj (.read 0) (.neg (.read 0))) 3)
  | ⟨2, _⟩ => (.branch (.read 0) 2 5)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.branch (.read 0) 5 0)
  | ⟨5, _⟩ => (.branch (.disj (.neg (.read 0)) (.neg (.read 0))) 0 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w310 : LocalSimulation new_w310 old_w310 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w310 old_w310 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w310 old_w310 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w310 old_w310 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w310 old_w310 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w310 old_w310 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w310 old_w310 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w310 {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w310, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w310, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w310, right, roots, el, er⟩ ⟨old_w310, right, roots, el, er⟩ sim_w310
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w310l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.disj (.neg (.read 0)) (.neg (.read 0))) 3)
  | ⟨1, _⟩ => (.write 0 (.disj (.read 0) (.neg (.read 0))) 3)
  | ⟨2, _⟩ => (.branch (.read 0) 2 5)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.branch (.read 0) 5 0)
  | ⟨5, _⟩ => (.branch (.disj (.neg (.read 0)) (.neg (.read 0))) 0 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w310l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.disj (.neg (.read 0)) (.neg (.read 0))) 3)
  | ⟨1, _⟩ => (.write 0 (.disj (.read 0) (.neg (.read 0))) 3)
  | ⟨2, _⟩ => (.branch (.read 0) 2 5)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.branch (.read 0) 5 0)
  | ⟨5, _⟩ => (.branch (.disj (.neg (.read 0)) (.neg (.read 0))) 0 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w310l : LocalSimulation new_w310l old_w310l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w310l old_w310l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.disj (.neg (.read 0)) (.neg (.read 0))) 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w310l old_w310l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.disj (.read 0) (.neg (.read 0))) 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w310l old_w310l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.read 0) 2 5 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w310l old_w310l ⟨3, by decide⟩ from learned_4_general _ _ 3 rfl)
    | ⟨4, _⟩ => (show PcSim new_w310l old_w310l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.read 0) 5 0 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w310l old_w310l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.disj (.neg (.read 0)) (.neg (.read 0))) 0 4 rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w310l {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w310l, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w310l, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w310l, right, roots, el, er⟩ ⟨old_w310l, right, roots, el, er⟩ sim_w310l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w312 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 6)
  | ⟨1, _⟩ => (.jump 1)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 0)
  | ⟨5, _⟩ => (.branch (.read 0) 5 2)
  | ⟨6, _⟩ => (.jump 0)
  | ⟨7, _⟩ => (.write 0 (.read 0) 1)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w312 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 6)
  | ⟨1, _⟩ => (.jump 1)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 0)
  | ⟨5, _⟩ => (.branch (.read 0) 5 2)
  | ⟨6, _⟩ => (.jump 0)
  | ⟨7, _⟩ => (.write 0 (.read 0) 1)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w312 : LocalSimulation new_w312 old_w312 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w312 old_w312 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w312 old_w312 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w312 old_w312 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w312 old_w312 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w312 old_w312 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w312 old_w312 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w312 old_w312 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w312 old_w312 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w312 {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w312, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w312, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w312, right, roots, el, er⟩ ⟨old_w312, right, roots, el, er⟩ sim_w312
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w312l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 6)
  | ⟨1, _⟩ => (.jump 1)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 0)
  | ⟨5, _⟩ => (.branch (.read 0) 5 2)
  | ⟨6, _⟩ => (.jump 0)
  | ⟨7, _⟩ => (.write 0 (.read 0) 1)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w312l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 6)
  | ⟨1, _⟩ => (.jump 1)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 0)
  | ⟨5, _⟩ => (.branch (.read 0) 5 2)
  | ⟨6, _⟩ => (.jump 0)
  | ⟨7, _⟩ => (.write 0 (.read 0) 1)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w312l : LocalSimulation new_w312l old_w312l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w312l old_w312l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 0) 6 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w312l old_w312l ⟨1, by decide⟩ from learned_2_general _ _ 1 1 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w312l old_w312l ⟨2, by decide⟩ from learned_2_general _ _ 2 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w312l old_w312l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.read 0) 0 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w312l old_w312l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.read 0) 0 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w312l old_w312l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.read 0) 5 2 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w312l old_w312l ⟨6, by decide⟩ from learned_2_general _ _ 6 0 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w312l old_w312l ⟨7, by decide⟩ from learned_0_general _ _ 7 0 (.read 0) 1 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w312l {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w312l, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w312l, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w312l, right, roots, el, er⟩ ⟨old_w312l, right, roots, el, er⟩ sim_w312l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w316 : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.conj (.read 0) (.constant false)) 0 (.neg (.disj (.read 0) (.read 0))) 2 4)
  | ⟨1, _⟩ => (.write 0 (.neg (.disj (.read 0) (.read 0))) 2)
  | ⟨2, _⟩ => (.jump 3)
  | ⟨3, _⟩ => (.write 0 (.read 0) 4)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨5, _⟩ => (.jump 5)
  | ⟨6, _⟩ => (.jump 4)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w316 : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.read 0) (.constant false)) 1 4)
  | ⟨1, _⟩ => (.write 0 (.neg (.disj (.read 0) (.read 0))) 2)
  | ⟨2, _⟩ => (.jump 3)
  | ⟨3, _⟩ => (.write 0 (.read 0) 4)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨5, _⟩ => (.jump 5)
  | ⟨6, _⟩ => (.jump 4)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w316 : LocalSimulation new_w316 old_w316 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w316 old_w316 ⟨0, by decide⟩ from pc_fuse _ _ _ 1 _ _ _ _ _ rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w316 old_w316 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w316 old_w316 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w316 old_w316 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w316 old_w316 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w316 old_w316 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w316 old_w316 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w316 {r : Nat} (right : Program 1 r) (roots : List (Config 1 7 r)) (el er : Bool)
    {s : Config 1 7 r} (h : Reach (⟨new_w316, right, roots, el, er⟩ : Network 1 7 r) s) :
    Reach (⟨old_w316, right, roots, el, er⟩ : Network 1 7 r) s :=
  reach_refinement ⟨new_w316, right, roots, el, er⟩ ⟨old_w316, right, roots, el, er⟩ sim_w316
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w316l : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.conj (.read 0) (.constant false)) 0 (.neg (.disj (.read 0) (.read 0))) 2 4)
  | ⟨1, _⟩ => (.write 0 (.neg (.disj (.read 0) (.read 0))) 2)
  | ⟨2, _⟩ => (.jump 3)
  | ⟨3, _⟩ => (.write 0 (.read 0) 4)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨5, _⟩ => (.jump 5)
  | ⟨6, _⟩ => (.jump 4)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w316l : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.conj (.read 0) (.constant false)) 1 4)
  | ⟨1, _⟩ => (.write 0 (.neg (.disj (.read 0) (.read 0))) 2)
  | ⟨2, _⟩ => (.jump 3)
  | ⟨3, _⟩ => (.write 0 (.read 0) 4)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨5, _⟩ => (.jump 5)
  | ⟨6, _⟩ => (.jump 4)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w316l : LocalSimulation new_w316l old_w316l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w316l old_w316l ⟨0, by decide⟩ from learned_3_general _ _ 0 (.conj (.read 0) (.constant false)) 0 (.neg (.disj (.read 0) (.read 0))) 2 4 1 rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w316l old_w316l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.neg (.disj (.read 0) (.read 0))) 2 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w316l old_w316l ⟨2, by decide⟩ from learned_2_general _ _ 2 3 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w316l old_w316l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.read 0) 4 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w316l old_w316l ⟨4, by decide⟩ from learned_2_general _ _ 4 2 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w316l old_w316l ⟨5, by decide⟩ from learned_2_general _ _ 5 5 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w316l old_w316l ⟨6, by decide⟩ from learned_2_general _ _ 6 4 rfl rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w316l {r : Nat} (right : Program 1 r) (roots : List (Config 1 7 r)) (el er : Bool)
    {s : Config 1 7 r} (h : Reach (⟨new_w316l, right, roots, el, er⟩ : Network 1 7 r) s) :
    Reach (⟨old_w316l, right, roots, el, er⟩ : Network 1 7 r) s :=
  reach_refinement ⟨new_w316l, right, roots, el, er⟩ ⟨old_w316l, right, roots, el, er⟩ sim_w316l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w322 : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 5 5)
  | ⟨1, _⟩ => (.write 0 (.read 2) 0)
  | ⟨2, _⟩ => (.branch (.read 0) 4 3)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => .halt
  | ⟨5, _⟩ => (.write 2 (.read 1) 5)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w322 : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 5 5)
  | ⟨1, _⟩ => (.write 0 (.read 2) 0)
  | ⟨2, _⟩ => (.branch (.read 0) 4 3)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => .halt
  | ⟨5, _⟩ => (.write 2 (.read 1) 5)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w322 : LocalSimulation new_w322 old_w322 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w322 old_w322 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w322 old_w322 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w322 old_w322 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w322 old_w322 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w322 old_w322 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w322 old_w322 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w322 {r : Nat} (right : Program 3 r) (roots : List (Config 3 6 r)) (el er : Bool)
    {s : Config 3 6 r} (h : Reach (⟨new_w322, right, roots, el, er⟩ : Network 3 6 r) s) :
    Reach (⟨old_w322, right, roots, el, er⟩ : Network 3 6 r) s :=
  reach_refinement ⟨new_w322, right, roots, el, er⟩ ⟨old_w322, right, roots, el, er⟩ sim_w322
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w322l : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 5 5)
  | ⟨1, _⟩ => (.write 0 (.read 2) 0)
  | ⟨2, _⟩ => (.branch (.read 0) 4 3)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => .halt
  | ⟨5, _⟩ => (.write 2 (.read 1) 5)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w322l : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 1) 5 5)
  | ⟨1, _⟩ => (.write 0 (.read 2) 0)
  | ⟨2, _⟩ => (.branch (.read 0) 4 3)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => .halt
  | ⟨5, _⟩ => (.write 2 (.read 1) 5)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w322l : LocalSimulation new_w322l old_w322l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w322l old_w322l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.read 1) 5 5 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w322l old_w322l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.read 2) 0 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w322l old_w322l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.read 0) 4 3 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w322l old_w322l ⟨3, by decide⟩ from learned_4_general _ _ 3 rfl)
    | ⟨4, _⟩ => (show PcSim new_w322l old_w322l ⟨4, by decide⟩ from learned_4_general _ _ 4 rfl)
    | ⟨5, _⟩ => (show PcSim new_w322l old_w322l ⟨5, by decide⟩ from learned_0_general _ _ 5 2 (.read 1) 5 rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w322l {r : Nat} (right : Program 3 r) (roots : List (Config 3 6 r)) (el er : Bool)
    {s : Config 3 6 r} (h : Reach (⟨new_w322l, right, roots, el, er⟩ : Network 3 6 r) s) :
    Reach (⟨old_w322l, right, roots, el, er⟩ : Network 3 6 r) s :=
  reach_refinement ⟨new_w322l, right, roots, el, er⟩ ⟨old_w322l, right, roots, el, er⟩ sim_w322l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w324 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.disj (.read 0) (.read 0)) (.read 0)) 2)
  | ⟨1, _⟩ => (.branch (.disj (.disj (.read 0) (.read 0)) (.conj (.constant false) (.read 0))) 1 2)
  | ⟨2, _⟩ => (.branch (.read 0) 0 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w324 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.disj (.read 0) (.read 0)) (.read 0)) 2)
  | ⟨1, _⟩ => (.branch (.disj (.disj (.read 0) (.read 0)) (.conj (.constant false) (.read 0))) 1 2)
  | ⟨2, _⟩ => (.branch (.read 0) 0 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w324 : LocalSimulation new_w324 old_w324 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w324 old_w324 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w324 old_w324 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w324 old_w324 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w324 {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w324, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w324, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w324, right, roots, el, er⟩ ⟨old_w324, right, roots, el, er⟩ sim_w324
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w324l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.disj (.read 0) (.read 0)) (.read 0)) 2)
  | ⟨1, _⟩ => (.branch (.disj (.disj (.read 0) (.read 0)) (.conj (.constant false) (.read 0))) 1 2)
  | ⟨2, _⟩ => (.branch (.read 0) 0 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w324l : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.disj (.read 0) (.read 0)) (.read 0)) 2)
  | ⟨1, _⟩ => (.branch (.disj (.disj (.read 0) (.read 0)) (.conj (.constant false) (.read 0))) 1 2)
  | ⟨2, _⟩ => (.branch (.read 0) 0 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w324l : LocalSimulation new_w324l old_w324l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w324l old_w324l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.conj (.disj (.read 0) (.read 0)) (.read 0)) 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w324l old_w324l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.disj (.disj (.read 0) (.read 0)) (.conj (.constant false) (.read 0))) 1 2 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w324l old_w324l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.read 0) 0 0 rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w324l {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_w324l, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_w324l, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_w324l, right, roots, el, er⟩ ⟨old_w324l, right, roots, el, er⟩ sim_w324l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w325 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.neg (.read 0)) (.read 0)) 0)
  | ⟨1, _⟩ => (.write 0 (.neg (.neg (.read 0))) 7)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 0 (.neg (.read 0)) 3)
  | ⟨4, _⟩ => (.jump 3)
  | ⟨5, _⟩ => (.write 0 (.disj (.disj (.read 0) (.read 0)) (.read 0)) 2)
  | ⟨6, _⟩ => (.write 0 (.read 0) 2)
  | ⟨7, _⟩ => (.write 0 (.read 0) 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w325 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.neg (.read 0)) (.read 0)) 0)
  | ⟨1, _⟩ => (.write 0 (.neg (.neg (.read 0))) 7)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 0 (.neg (.read 0)) 3)
  | ⟨4, _⟩ => (.jump 3)
  | ⟨5, _⟩ => (.write 0 (.disj (.disj (.read 0) (.read 0)) (.read 0)) 2)
  | ⟨6, _⟩ => (.write 0 (.read 0) 2)
  | ⟨7, _⟩ => (.write 0 (.read 0) 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w325 : LocalSimulation new_w325 old_w325 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w325 old_w325 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w325 old_w325 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w325 old_w325 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w325 old_w325 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w325 old_w325 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w325 old_w325 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w325 old_w325 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w325 old_w325 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w325 {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w325, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w325, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w325, right, roots, el, er⟩ ⟨old_w325, right, roots, el, er⟩ sim_w325
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w325l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.neg (.read 0)) (.read 0)) 0)
  | ⟨1, _⟩ => (.write 0 (.neg (.neg (.read 0))) 7)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 0 (.neg (.read 0)) 3)
  | ⟨4, _⟩ => (.jump 3)
  | ⟨5, _⟩ => (.write 0 (.disj (.disj (.read 0) (.read 0)) (.read 0)) 2)
  | ⟨6, _⟩ => (.write 0 (.read 0) 2)
  | ⟨7, _⟩ => (.write 0 (.read 0) 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w325l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.conj (.neg (.read 0)) (.read 0)) 0)
  | ⟨1, _⟩ => (.write 0 (.neg (.neg (.read 0))) 7)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 0 (.neg (.read 0)) 3)
  | ⟨4, _⟩ => (.jump 3)
  | ⟨5, _⟩ => (.write 0 (.disj (.disj (.read 0) (.read 0)) (.read 0)) 2)
  | ⟨6, _⟩ => (.write 0 (.read 0) 2)
  | ⟨7, _⟩ => (.write 0 (.read 0) 4)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w325l : LocalSimulation new_w325l old_w325l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w325l old_w325l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.conj (.neg (.read 0)) (.read 0)) 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w325l old_w325l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.neg (.neg (.read 0))) 7 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w325l old_w325l ⟨2, by decide⟩ from learned_2_general _ _ 2 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w325l old_w325l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.neg (.read 0)) 3 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w325l old_w325l ⟨4, by decide⟩ from learned_2_general _ _ 4 3 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w325l old_w325l ⟨5, by decide⟩ from learned_0_general _ _ 5 0 (.disj (.disj (.read 0) (.read 0)) (.read 0)) 2 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w325l old_w325l ⟨6, by decide⟩ from learned_0_general _ _ 6 0 (.read 0) 2 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w325l old_w325l ⟨7, by decide⟩ from learned_0_general _ _ 7 0 (.read 0) 4 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w325l {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w325l, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w325l, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w325l, right, roots, el, er⟩ ⟨old_w325l, right, roots, el, er⟩ sim_w325l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w330 : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 0)
  | ⟨1, _⟩ => (.branch (.read 0) 3 0)
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.write 0 (.disj (.read 0) (.read 0)) 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w330 : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 0)
  | ⟨1, _⟩ => (.branch (.read 0) 3 0)
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.write 0 (.disj (.read 0) (.read 0)) 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w330 : LocalSimulation new_w330 old_w330 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w330 old_w330 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w330 old_w330 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w330 old_w330 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w330 old_w330 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w330 {r : Nat} (right : Program 1 r) (roots : List (Config 1 4 r)) (el er : Bool)
    {s : Config 1 4 r} (h : Reach (⟨new_w330, right, roots, el, er⟩ : Network 1 4 r) s) :
    Reach (⟨old_w330, right, roots, el, er⟩ : Network 1 4 r) s :=
  reach_refinement ⟨new_w330, right, roots, el, er⟩ ⟨old_w330, right, roots, el, er⟩ sim_w330
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w330l : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 0)
  | ⟨1, _⟩ => (.branch (.read 0) 3 0)
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.write 0 (.disj (.read 0) (.read 0)) 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w330l : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 0)
  | ⟨1, _⟩ => (.branch (.read 0) 3 0)
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.write 0 (.disj (.read 0) (.read 0)) 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w330l : LocalSimulation new_w330l old_w330l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w330l old_w330l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 0) 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w330l old_w330l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.read 0) 3 0 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w330l old_w330l ⟨2, by decide⟩ from learned_2_general _ _ 2 0 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w330l old_w330l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.disj (.read 0) (.read 0)) 3 rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w330l {r : Nat} (right : Program 1 r) (roots : List (Config 1 4 r)) (el er : Bool)
    {s : Config 1 4 r} (h : Reach (⟨new_w330l, right, roots, el, er⟩ : Network 1 4 r) s) :
    Reach (⟨old_w330l, right, roots, el, er⟩ : Network 1 4 r) s :=
  reach_refinement ⟨new_w330l, right, roots, el, er⟩ ⟨old_w330l, right, roots, el, er⟩ sim_w330l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w331 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.constant false) 6 4)
  | ⟨2, _⟩ => (.atomicTestWrite (.neg (.disj (.constant false) (.read 0))) 0 (.constant false) 6 2)
  | ⟨3, _⟩ => (.write 0 (.disj (.read 0) (.read 0)) 0)
  | ⟨4, _⟩ => (.branch (.neg (.conj (.read 0) (.read 0))) 7 2)
  | ⟨5, _⟩ => (.write 0 (.constant false) 6)
  | ⟨6, _⟩ => (.jump 7)
  | ⟨7, _⟩ => (.write 0 (.conj (.constant true) (.conj (.read 0) (.constant true))) 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w331 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.branch (.neg (.read 0)) 5 4)
  | ⟨2, _⟩ => (.branch (.neg (.disj (.constant false) (.read 0))) 5 2)
  | ⟨3, _⟩ => (.write 0 (.disj (.read 0) (.read 0)) 0)
  | ⟨4, _⟩ => (.branch (.neg (.conj (.read 0) (.read 0))) 7 2)
  | ⟨5, _⟩ => (.write 0 (.constant false) 6)
  | ⟨6, _⟩ => (.jump 7)
  | ⟨7, _⟩ => (.write 0 (.conj (.constant true) (.conj (.read 0) (.constant true))) 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w331 : LocalSimulation new_w331 old_w331 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w331 old_w331 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w331 old_w331 ⟨1, by decide⟩ from pc_fuse _ _ _ 5 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w331 old_w331 ⟨2, by decide⟩ from pc_fuse _ _ _ 5 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w331 old_w331 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w331 old_w331 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w331 old_w331 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w331 old_w331 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w331 old_w331 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w331 {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w331, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w331, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w331, right, roots, el, er⟩ ⟨old_w331, right, roots, el, er⟩ sim_w331
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w331l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.constant false) 6 4)
  | ⟨2, _⟩ => (.atomicTestWrite (.neg (.disj (.constant false) (.read 0))) 0 (.constant false) 6 2)
  | ⟨3, _⟩ => (.write 0 (.disj (.read 0) (.read 0)) 0)
  | ⟨4, _⟩ => (.branch (.neg (.conj (.read 0) (.read 0))) 7 2)
  | ⟨5, _⟩ => (.write 0 (.constant false) 6)
  | ⟨6, _⟩ => (.jump 7)
  | ⟨7, _⟩ => (.write 0 (.conj (.constant true) (.conj (.read 0) (.constant true))) 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w331l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.branch (.neg (.read 0)) 5 4)
  | ⟨2, _⟩ => (.branch (.neg (.disj (.constant false) (.read 0))) 5 2)
  | ⟨3, _⟩ => (.write 0 (.disj (.read 0) (.read 0)) 0)
  | ⟨4, _⟩ => (.branch (.neg (.conj (.read 0) (.read 0))) 7 2)
  | ⟨5, _⟩ => (.write 0 (.constant false) 6)
  | ⟨6, _⟩ => (.jump 7)
  | ⟨7, _⟩ => (.write 0 (.conj (.constant true) (.conj (.read 0) (.constant true))) 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w331l : LocalSimulation new_w331l old_w331l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w331l old_w331l ⟨0, by decide⟩ from learned_4_general _ _ 0 rfl)
    | ⟨1, _⟩ => (show PcSim new_w331l old_w331l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.neg (.read 0)) 0 (.constant false) 6 4 5 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w331l old_w331l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.neg (.disj (.constant false) (.read 0))) 0 (.constant false) 6 2 5 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w331l old_w331l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.disj (.read 0) (.read 0)) 0 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w331l old_w331l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.neg (.conj (.read 0) (.read 0))) 7 2 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w331l old_w331l ⟨5, by decide⟩ from learned_0_general _ _ 5 0 (.constant false) 6 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w331l old_w331l ⟨6, by decide⟩ from learned_2_general _ _ 6 7 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w331l old_w331l ⟨7, by decide⟩ from learned_0_general _ _ 7 0 (.conj (.constant true) (.conj (.read 0) (.constant true))) 2 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w331l {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w331l, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w331l, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w331l, right, roots, el, er⟩ ⟨old_w331l, right, roots, el, er⟩ sim_w331l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w333 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 0) 2)
  | ⟨1, _⟩ => (.atomicTestWrite (.disj (.read 0) (.read 0)) 1 (.read 0) 2 1)
  | ⟨2, _⟩ => (.atomicTestWrite (.neg (.read 1)) 1 (.read 0) 2 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w333 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 0) 2)
  | ⟨1, _⟩ => (.branch (.disj (.read 0) (.read 0)) 0 1)
  | ⟨2, _⟩ => (.branch (.neg (.read 1)) 0 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w333 : LocalSimulation new_w333 old_w333 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w333 old_w333 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w333 old_w333 ⟨1, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w333 old_w333 ⟨2, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w333 {r : Nat} (right : Program 2 r) (roots : List (Config 2 3 r)) (el er : Bool)
    {s : Config 2 3 r} (h : Reach (⟨new_w333, right, roots, el, er⟩ : Network 2 3 r) s) :
    Reach (⟨old_w333, right, roots, el, er⟩ : Network 2 3 r) s :=
  reach_refinement ⟨new_w333, right, roots, el, er⟩ ⟨old_w333, right, roots, el, er⟩ sim_w333
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w333l : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 0) 2)
  | ⟨1, _⟩ => (.atomicTestWrite (.disj (.read 0) (.read 0)) 1 (.read 0) 2 1)
  | ⟨2, _⟩ => (.atomicTestWrite (.neg (.read 1)) 1 (.read 0) 2 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w333l : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 0) 2)
  | ⟨1, _⟩ => (.branch (.disj (.read 0) (.read 0)) 0 1)
  | ⟨2, _⟩ => (.branch (.neg (.read 1)) 0 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w333l : LocalSimulation new_w333l old_w333l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w333l old_w333l ⟨0, by decide⟩ from learned_0_general _ _ 0 1 (.read 0) 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w333l old_w333l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.disj (.read 0) (.read 0)) 1 (.read 0) 2 1 0 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w333l old_w333l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.neg (.read 1)) 1 (.read 0) 2 0 0 rfl rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w333l {r : Nat} (right : Program 2 r) (roots : List (Config 2 3 r)) (el er : Bool)
    {s : Config 2 3 r} (h : Reach (⟨new_w333l, right, roots, el, er⟩ : Network 2 3 r) s) :
    Reach (⟨old_w333l, right, roots, el, er⟩ : Network 2 3 r) s :=
  reach_refinement ⟨new_w333l, right, roots, el, er⟩ ⟨old_w333l, right, roots, el, er⟩ sim_w333l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w337 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.conj (.read 0) (.read 1)) 2)
  | ⟨1, _⟩ => (.jump 0)
  | ⟨2, _⟩ => (.atomicTestWrite (.neg (.read 0)) 1 (.conj (.read 0) (.read 1)) 2 1)
  | ⟨3, _⟩ => (.atomicTestWrite (.read 2) 1 (.conj (.read 0) (.read 1)) 2 0)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w337 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.conj (.read 0) (.read 1)) 2)
  | ⟨1, _⟩ => (.jump 0)
  | ⟨2, _⟩ => (.branch (.neg (.read 0)) 0 1)
  | ⟨3, _⟩ => (.branch (.read 2) 0 0)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w337 : LocalSimulation new_w337 old_w337 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w337 old_w337 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w337 old_w337 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w337 old_w337 ⟨2, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w337 old_w337 ⟨3, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w337 {r : Nat} (right : Program 3 r) (roots : List (Config 3 4 r)) (el er : Bool)
    {s : Config 3 4 r} (h : Reach (⟨new_w337, right, roots, el, er⟩ : Network 3 4 r) s) :
    Reach (⟨old_w337, right, roots, el, er⟩ : Network 3 4 r) s :=
  reach_refinement ⟨new_w337, right, roots, el, er⟩ ⟨old_w337, right, roots, el, er⟩ sim_w337
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w337l : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.conj (.read 0) (.read 1)) 2)
  | ⟨1, _⟩ => (.jump 0)
  | ⟨2, _⟩ => (.atomicTestWrite (.neg (.read 0)) 1 (.conj (.read 0) (.read 1)) 2 1)
  | ⟨3, _⟩ => (.atomicTestWrite (.read 2) 1 (.conj (.read 0) (.read 1)) 2 0)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w337l : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.conj (.read 0) (.read 1)) 2)
  | ⟨1, _⟩ => (.jump 0)
  | ⟨2, _⟩ => (.branch (.neg (.read 0)) 0 1)
  | ⟨3, _⟩ => (.branch (.read 2) 0 0)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w337l : LocalSimulation new_w337l old_w337l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w337l old_w337l ⟨0, by decide⟩ from learned_0_general _ _ 0 1 (.conj (.read 0) (.read 1)) 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w337l old_w337l ⟨1, by decide⟩ from learned_2_general _ _ 1 0 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w337l old_w337l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.neg (.read 0)) 1 (.conj (.read 0) (.read 1)) 2 1 0 rfl rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w337l old_w337l ⟨3, by decide⟩ from learned_3_general _ _ 3 (.read 2) 1 (.conj (.read 0) (.read 1)) 2 0 0 rfl rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w337l {r : Nat} (right : Program 3 r) (roots : List (Config 3 4 r)) (el er : Bool)
    {s : Config 3 4 r} (h : Reach (⟨new_w337l, right, roots, el, er⟩ : Network 3 4 r) s) :
    Reach (⟨old_w337l, right, roots, el, er⟩ : Network 3 4 r) s :=
  reach_refinement ⟨new_w337l, right, roots, el, er⟩ ⟨old_w337l, right, roots, el, er⟩ sim_w337l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w340 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.disj (.read 1) (.conj (.read 1) (.read 0))) 0)
  | ⟨1, _⟩ => (.branch (.neg (.read 1)) 0 0)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.jump 3)
  | ⟨4, _⟩ => (.jump 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w340 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.disj (.read 1) (.conj (.read 1) (.read 0))) 0)
  | ⟨1, _⟩ => (.branch (.neg (.read 1)) 0 0)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.jump 3)
  | ⟨4, _⟩ => (.jump 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w340 : LocalSimulation new_w340 old_w340 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w340 old_w340 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w340 old_w340 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w340 old_w340 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w340 old_w340 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w340 old_w340 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w340 {r : Nat} (right : Program 2 r) (roots : List (Config 2 5 r)) (el er : Bool)
    {s : Config 2 5 r} (h : Reach (⟨new_w340, right, roots, el, er⟩ : Network 2 5 r) s) :
    Reach (⟨old_w340, right, roots, el, er⟩ : Network 2 5 r) s :=
  reach_refinement ⟨new_w340, right, roots, el, er⟩ ⟨old_w340, right, roots, el, er⟩ sim_w340
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w340l : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.disj (.read 1) (.conj (.read 1) (.read 0))) 0)
  | ⟨1, _⟩ => (.branch (.neg (.read 1)) 0 0)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.jump 3)
  | ⟨4, _⟩ => (.jump 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w340l : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.disj (.read 1) (.conj (.read 1) (.read 0))) 0)
  | ⟨1, _⟩ => (.branch (.neg (.read 1)) 0 0)
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.jump 3)
  | ⟨4, _⟩ => (.jump 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w340l : LocalSimulation new_w340l old_w340l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w340l old_w340l ⟨0, by decide⟩ from learned_0_general _ _ 0 1 (.disj (.read 1) (.conj (.read 1) (.read 0))) 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w340l old_w340l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.neg (.read 1)) 0 0 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w340l old_w340l ⟨2, by decide⟩ from learned_4_general _ _ 2 rfl)
    | ⟨3, _⟩ => (show PcSim new_w340l old_w340l ⟨3, by decide⟩ from learned_2_general _ _ 3 3 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w340l old_w340l ⟨4, by decide⟩ from learned_2_general _ _ 4 3 rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w340l {r : Nat} (right : Program 2 r) (roots : List (Config 2 5 r)) (el er : Bool)
    {s : Config 2 5 r} (h : Reach (⟨new_w340l, right, roots, el, er⟩ : Network 2 5 r) s) :
    Reach (⟨old_w340l, right, roots, el, er⟩ : Network 2 5 r) s :=
  reach_refinement ⟨new_w340l, right, roots, el, er⟩ ⟨old_w340l, right, roots, el, er⟩ sim_w340l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w342 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 1) 1)
  | ⟨1, _⟩ => (.atomicTestWrite (.conj (.neg (.read 1)) (.disj (.read 1) (.read 0))) 1 (.read 1) 1 1)
  | ⟨2, _⟩ => (.branch (.conj (.read 2) (.read 0)) 3 0)
  | ⟨3, _⟩ => (.write 1 (.read 2) 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w342 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 1) 1)
  | ⟨1, _⟩ => (.branch (.conj (.neg (.read 1)) (.disj (.read 1) (.read 0))) 0 1)
  | ⟨2, _⟩ => (.branch (.conj (.read 2) (.read 0)) 3 0)
  | ⟨3, _⟩ => (.write 1 (.read 2) 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w342 : LocalSimulation new_w342 old_w342 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w342 old_w342 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w342 old_w342 ⟨1, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w342 old_w342 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w342 old_w342 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w342 {r : Nat} (right : Program 3 r) (roots : List (Config 3 4 r)) (el er : Bool)
    {s : Config 3 4 r} (h : Reach (⟨new_w342, right, roots, el, er⟩ : Network 3 4 r) s) :
    Reach (⟨old_w342, right, roots, el, er⟩ : Network 3 4 r) s :=
  reach_refinement ⟨new_w342, right, roots, el, er⟩ ⟨old_w342, right, roots, el, er⟩ sim_w342
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w342l : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 1) 1)
  | ⟨1, _⟩ => (.atomicTestWrite (.conj (.neg (.read 1)) (.disj (.read 1) (.read 0))) 1 (.read 1) 1 1)
  | ⟨2, _⟩ => (.branch (.conj (.read 2) (.read 0)) 3 0)
  | ⟨3, _⟩ => (.write 1 (.read 2) 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w342l : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 1 (.read 1) 1)
  | ⟨1, _⟩ => (.branch (.conj (.neg (.read 1)) (.disj (.read 1) (.read 0))) 0 1)
  | ⟨2, _⟩ => (.branch (.conj (.read 2) (.read 0)) 3 0)
  | ⟨3, _⟩ => (.write 1 (.read 2) 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w342l : LocalSimulation new_w342l old_w342l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w342l old_w342l ⟨0, by decide⟩ from learned_0_general _ _ 0 1 (.read 1) 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w342l old_w342l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.conj (.neg (.read 1)) (.disj (.read 1) (.read 0))) 1 (.read 1) 1 1 0 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w342l old_w342l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.conj (.read 2) (.read 0)) 3 0 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w342l old_w342l ⟨3, by decide⟩ from learned_0_general _ _ 3 1 (.read 2) 3 rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w342l {r : Nat} (right : Program 3 r) (roots : List (Config 3 4 r)) (el er : Bool)
    {s : Config 3 4 r} (h : Reach (⟨new_w342l, right, roots, el, er⟩ : Network 3 4 r) s) :
    Reach (⟨old_w342l, right, roots, el, er⟩ : Network 3 4 r) s :=
  reach_refinement ⟨new_w342l, right, roots, el, er⟩ ⟨old_w342l, right, roots, el, er⟩ sim_w342l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w346 : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 3 0)
  | ⟨1, _⟩ => (.write 1 (.neg (.read 1)) 3)
  | ⟨2, _⟩ => (.branch (.constant false) 1 2)
  | ⟨3, _⟩ => (.branch (.read 2) 4 2)
  | ⟨4, _⟩ => (.branch (.read 0) 4 2)
  | ⟨5, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w346 : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 3 0)
  | ⟨1, _⟩ => (.write 1 (.neg (.read 1)) 3)
  | ⟨2, _⟩ => (.branch (.constant false) 1 2)
  | ⟨3, _⟩ => (.branch (.read 2) 4 2)
  | ⟨4, _⟩ => (.branch (.read 0) 4 2)
  | ⟨5, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w346 : LocalSimulation new_w346 old_w346 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w346 old_w346 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w346 old_w346 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w346 old_w346 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w346 old_w346 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w346 old_w346 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w346 old_w346 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w346 {r : Nat} (right : Program 3 r) (roots : List (Config 3 6 r)) (el er : Bool)
    {s : Config 3 6 r} (h : Reach (⟨new_w346, right, roots, el, er⟩ : Network 3 6 r) s) :
    Reach (⟨old_w346, right, roots, el, er⟩ : Network 3 6 r) s :=
  reach_refinement ⟨new_w346, right, roots, el, er⟩ ⟨old_w346, right, roots, el, er⟩ sim_w346
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w346l : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 3 0)
  | ⟨1, _⟩ => (.write 1 (.neg (.read 1)) 3)
  | ⟨2, _⟩ => (.branch (.constant false) 1 2)
  | ⟨3, _⟩ => (.branch (.read 2) 4 2)
  | ⟨4, _⟩ => (.branch (.read 0) 4 2)
  | ⟨5, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w346l : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 3 0)
  | ⟨1, _⟩ => (.write 1 (.neg (.read 1)) 3)
  | ⟨2, _⟩ => (.branch (.constant false) 1 2)
  | ⟨3, _⟩ => (.branch (.read 2) 4 2)
  | ⟨4, _⟩ => (.branch (.read 0) 4 2)
  | ⟨5, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w346l : LocalSimulation new_w346l old_w346l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w346l old_w346l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.read 0) 3 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w346l old_w346l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.neg (.read 1)) 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w346l old_w346l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.constant false) 1 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w346l old_w346l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.read 2) 4 2 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w346l old_w346l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.read 0) 4 2 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w346l old_w346l ⟨5, by decide⟩ from learned_0_general _ _ 5 0 (.neg (.read 0)) 1 rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w346l {r : Nat} (right : Program 3 r) (roots : List (Config 3 6 r)) (el er : Bool)
    {s : Config 3 6 r} (h : Reach (⟨new_w346l, right, roots, el, er⟩ : Network 3 6 r) s) :
    Reach (⟨old_w346l, right, roots, el, er⟩ : Network 3 6 r) s :=
  reach_refinement ⟨new_w346l, right, roots, el, er⟩ ⟨old_w346l, right, roots, el, er⟩ sim_w346l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w349 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 1)
  | ⟨1, _⟩ => (.jump 1)
  | ⟨2, _⟩ => (.write 0 (.conj (.disj (.read 0) (.read 0)) (.disj (.read 0) (.read 0))) 5)
  | ⟨3, _⟩ => (.write 0 (.read 0) 3)
  | ⟨4, _⟩ => (.branch (.neg (.read 0)) 0 2)
  | ⟨5, _⟩ => (.branch (.read 0) 4 1)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w349 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 1)
  | ⟨1, _⟩ => (.jump 1)
  | ⟨2, _⟩ => (.write 0 (.conj (.disj (.read 0) (.read 0)) (.disj (.read 0) (.read 0))) 5)
  | ⟨3, _⟩ => (.write 0 (.read 0) 3)
  | ⟨4, _⟩ => (.branch (.neg (.read 0)) 0 2)
  | ⟨5, _⟩ => (.branch (.read 0) 4 1)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w349 : LocalSimulation new_w349 old_w349 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w349 old_w349 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w349 old_w349 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w349 old_w349 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w349 old_w349 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w349 old_w349 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w349 old_w349 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w349 {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w349, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w349, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w349, right, roots, el, er⟩ ⟨old_w349, right, roots, el, er⟩ sim_w349
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w349l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 1)
  | ⟨1, _⟩ => (.jump 1)
  | ⟨2, _⟩ => (.write 0 (.conj (.disj (.read 0) (.read 0)) (.disj (.read 0) (.read 0))) 5)
  | ⟨3, _⟩ => (.write 0 (.read 0) 3)
  | ⟨4, _⟩ => (.branch (.neg (.read 0)) 0 2)
  | ⟨5, _⟩ => (.branch (.read 0) 4 1)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w349l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 1)
  | ⟨1, _⟩ => (.jump 1)
  | ⟨2, _⟩ => (.write 0 (.conj (.disj (.read 0) (.read 0)) (.disj (.read 0) (.read 0))) 5)
  | ⟨3, _⟩ => (.write 0 (.read 0) 3)
  | ⟨4, _⟩ => (.branch (.neg (.read 0)) 0 2)
  | ⟨5, _⟩ => (.branch (.read 0) 4 1)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w349l : LocalSimulation new_w349l old_w349l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w349l old_w349l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 0) 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w349l old_w349l ⟨1, by decide⟩ from learned_2_general _ _ 1 1 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w349l old_w349l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.conj (.disj (.read 0) (.read 0)) (.disj (.read 0) (.read 0))) 5 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w349l old_w349l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.read 0) 3 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w349l old_w349l ⟨4, by decide⟩ from learned_1_general _ _ 4 (.neg (.read 0)) 0 2 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w349l old_w349l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.read 0) 4 1 rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w349l {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w349l, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w349l, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w349l, right, roots, el, er⟩ ⟨old_w349l, right, roots, el, er⟩ sim_w349l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w350 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.conj (.read 1) (.disj (.read 1) (.read 2))) 7)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.disj (.neg (.constant false)) (.neg (.read 2))) 6)
  | ⟨3, _⟩ => (.write 0 (.read 0) 4)
  | ⟨4, _⟩ => .halt
  | ⟨5, _⟩ => (.jump 4)
  | ⟨6, _⟩ => (.write 0 (.disj (.constant false) (.conj (.constant true) (.read 0))) 5)
  | ⟨7, _⟩ => (.atomicTestWrite (.neg (.disj (.read 0) (.read 0))) 0 (.disj (.neg (.constant false)) (.neg (.read 2))) 6 0)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w350 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.conj (.read 1) (.disj (.read 1) (.read 2))) 7)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.disj (.neg (.constant false)) (.neg (.read 2))) 6)
  | ⟨3, _⟩ => (.write 0 (.read 0) 4)
  | ⟨4, _⟩ => .halt
  | ⟨5, _⟩ => (.jump 4)
  | ⟨6, _⟩ => (.write 0 (.disj (.constant false) (.conj (.constant true) (.read 0))) 5)
  | ⟨7, _⟩ => (.branch (.neg (.disj (.read 0) (.read 0))) 2 0)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w350 : LocalSimulation new_w350 old_w350 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w350 old_w350 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w350 old_w350 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w350 old_w350 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w350 old_w350 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w350 old_w350 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w350 old_w350 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w350 old_w350 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w350 old_w350 ⟨7, by decide⟩ from pc_fuse _ _ _ 2 _ _ _ _ _ rfl rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w350 {r : Nat} (right : Program 3 r) (roots : List (Config 3 8 r)) (el er : Bool)
    {s : Config 3 8 r} (h : Reach (⟨new_w350, right, roots, el, er⟩ : Network 3 8 r) s) :
    Reach (⟨old_w350, right, roots, el, er⟩ : Network 3 8 r) s :=
  reach_refinement ⟨new_w350, right, roots, el, er⟩ ⟨old_w350, right, roots, el, er⟩ sim_w350
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w350l : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.conj (.read 1) (.disj (.read 1) (.read 2))) 7)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.disj (.neg (.constant false)) (.neg (.read 2))) 6)
  | ⟨3, _⟩ => (.write 0 (.read 0) 4)
  | ⟨4, _⟩ => .halt
  | ⟨5, _⟩ => (.jump 4)
  | ⟨6, _⟩ => (.write 0 (.disj (.constant false) (.conj (.constant true) (.read 0))) 5)
  | ⟨7, _⟩ => (.atomicTestWrite (.neg (.disj (.read 0) (.read 0))) 0 (.disj (.neg (.constant false)) (.neg (.read 2))) 6 0)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w350l : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.conj (.read 1) (.disj (.read 1) (.read 2))) 7)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.disj (.neg (.constant false)) (.neg (.read 2))) 6)
  | ⟨3, _⟩ => (.write 0 (.read 0) 4)
  | ⟨4, _⟩ => .halt
  | ⟨5, _⟩ => (.jump 4)
  | ⟨6, _⟩ => (.write 0 (.disj (.constant false) (.conj (.constant true) (.read 0))) 5)
  | ⟨7, _⟩ => (.branch (.neg (.disj (.read 0) (.read 0))) 2 0)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w350l : LocalSimulation new_w350l old_w350l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w350l old_w350l ⟨0, by decide⟩ from learned_0_general _ _ 0 2 (.conj (.read 1) (.disj (.read 1) (.read 2))) 7 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w350l old_w350l ⟨1, by decide⟩ from learned_4_general _ _ 1 rfl)
    | ⟨2, _⟩ => (show PcSim new_w350l old_w350l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.disj (.neg (.constant false)) (.neg (.read 2))) 6 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w350l old_w350l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.read 0) 4 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w350l old_w350l ⟨4, by decide⟩ from learned_4_general _ _ 4 rfl)
    | ⟨5, _⟩ => (show PcSim new_w350l old_w350l ⟨5, by decide⟩ from learned_2_general _ _ 5 4 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w350l old_w350l ⟨6, by decide⟩ from learned_0_general _ _ 6 0 (.disj (.constant false) (.conj (.constant true) (.read 0))) 5 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w350l old_w350l ⟨7, by decide⟩ from learned_3_general _ _ 7 (.neg (.disj (.read 0) (.read 0))) 0 (.disj (.neg (.constant false)) (.neg (.read 2))) 6 0 2 rfl rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w350l {r : Nat} (right : Program 3 r) (roots : List (Config 3 8 r)) (el er : Bool)
    {s : Config 3 8 r} (h : Reach (⟨new_w350l, right, roots, el, er⟩ : Network 3 8 r) s) :
    Reach (⟨old_w350l, right, roots, el, er⟩ : Network 3 8 r) s :=
  reach_refinement ⟨new_w350l, right, roots, el, er⟩ ⟨old_w350l, right, roots, el, er⟩ sim_w350l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w352 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.write 1 (.conj (.read 0) (.read 0)) 2)
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.branch (.read 0) 1 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w352 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.write 1 (.conj (.read 0) (.read 0)) 2)
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.branch (.read 0) 1 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w352 : LocalSimulation new_w352 old_w352 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w352 old_w352 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w352 old_w352 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w352 old_w352 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w352 old_w352 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w352 {r : Nat} (right : Program 3 r) (roots : List (Config 3 4 r)) (el er : Bool)
    {s : Config 3 4 r} (h : Reach (⟨new_w352, right, roots, el, er⟩ : Network 3 4 r) s) :
    Reach (⟨old_w352, right, roots, el, er⟩ : Network 3 4 r) s :=
  reach_refinement ⟨new_w352, right, roots, el, er⟩ ⟨old_w352, right, roots, el, er⟩ sim_w352
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w352l : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.write 1 (.conj (.read 0) (.read 0)) 2)
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.branch (.read 0) 1 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w352l : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.write 1 (.conj (.read 0) (.read 0)) 2)
  | ⟨2, _⟩ => (.jump 0)
  | ⟨3, _⟩ => (.branch (.read 0) 1 3)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w352l : LocalSimulation new_w352l old_w352l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w352l old_w352l ⟨0, by decide⟩ from learned_4_general _ _ 0 rfl)
    | ⟨1, _⟩ => (show PcSim new_w352l old_w352l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.conj (.read 0) (.read 0)) 2 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w352l old_w352l ⟨2, by decide⟩ from learned_2_general _ _ 2 0 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w352l old_w352l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.read 0) 1 3 rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w352l {r : Nat} (right : Program 3 r) (roots : List (Config 3 4 r)) (el er : Bool)
    {s : Config 3 4 r} (h : Reach (⟨new_w352l, right, roots, el, er⟩ : Network 3 4 r) s) :
    Reach (⟨old_w352l, right, roots, el, er⟩ : Network 3 4 r) s :=
  reach_refinement ⟨new_w352l, right, roots, el, er⟩ ⟨old_w352l, right, roots, el, er⟩ sim_w352l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w353 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 3)
  | ⟨1, _⟩ => (.write 0 (.read 0) 4)
  | ⟨2, _⟩ => (.write 0 (.conj (.neg (.read 0)) (.constant true)) 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 0)
  | ⟨4, _⟩ => (.write 0 (.conj (.conj (.read 0) (.read 0)) (.read 0)) 5)
  | ⟨5, _⟩ => (.atomicTestWrite (.disj (.constant false) (.disj (.constant true) (.read 0))) 0 (.conj (.neg (.read 0)) (.constant true)) 2 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w353 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 3)
  | ⟨1, _⟩ => (.write 0 (.read 0) 4)
  | ⟨2, _⟩ => (.write 0 (.conj (.neg (.read 0)) (.constant true)) 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 0)
  | ⟨4, _⟩ => (.write 0 (.conj (.conj (.read 0) (.read 0)) (.read 0)) 5)
  | ⟨5, _⟩ => (.branch (.disj (.constant false) (.disj (.constant true) (.read 0))) 2 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w353 : LocalSimulation new_w353 old_w353 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w353 old_w353 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w353 old_w353 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w353 old_w353 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w353 old_w353 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w353 old_w353 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w353 old_w353 ⟨5, by decide⟩ from pc_fuse _ _ _ 2 _ _ _ _ _ rfl rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w353 {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w353, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w353, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w353, right, roots, el, er⟩ ⟨old_w353, right, roots, el, er⟩ sim_w353
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w353l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 3)
  | ⟨1, _⟩ => (.write 0 (.read 0) 4)
  | ⟨2, _⟩ => (.write 0 (.conj (.neg (.read 0)) (.constant true)) 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 0)
  | ⟨4, _⟩ => (.write 0 (.conj (.conj (.read 0) (.read 0)) (.read 0)) 5)
  | ⟨5, _⟩ => (.atomicTestWrite (.disj (.constant false) (.disj (.constant true) (.read 0))) 0 (.conj (.neg (.read 0)) (.constant true)) 2 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w353l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 3)
  | ⟨1, _⟩ => (.write 0 (.read 0) 4)
  | ⟨2, _⟩ => (.write 0 (.conj (.neg (.read 0)) (.constant true)) 2)
  | ⟨3, _⟩ => (.write 0 (.read 0) 0)
  | ⟨4, _⟩ => (.write 0 (.conj (.conj (.read 0) (.read 0)) (.read 0)) 5)
  | ⟨5, _⟩ => (.branch (.disj (.constant false) (.disj (.constant true) (.read 0))) 2 4)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w353l : LocalSimulation new_w353l old_w353l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w353l old_w353l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 0) 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w353l old_w353l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.read 0) 4 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w353l old_w353l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.conj (.neg (.read 0)) (.constant true)) 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w353l old_w353l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.read 0) 0 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w353l old_w353l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.conj (.conj (.read 0) (.read 0)) (.read 0)) 5 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w353l old_w353l ⟨5, by decide⟩ from learned_3_general _ _ 5 (.disj (.constant false) (.disj (.constant true) (.read 0))) 0 (.conj (.neg (.read 0)) (.constant true)) 2 4 2 rfl rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w353l {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w353l, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w353l, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w353l, right, roots, el, er⟩ ⟨old_w353l, right, roots, el, er⟩ sim_w353l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w354 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 6)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 1) 0 (.read 0) 3 4)
  | ⟨2, _⟩ => (.write 0 (.read 0) 3)
  | ⟨3, _⟩ => (.atomicTestWrite (.disj (.constant false) (.disj (.read 1) (.constant true))) 0 (.read 1) 6 1)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨5, _⟩ => (.branch (.conj (.read 1) (.read 0)) 3 3)
  | ⟨6, _⟩ => .halt
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w354 : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 6)
  | ⟨1, _⟩ => (.branch (.read 1) 2 4)
  | ⟨2, _⟩ => (.write 0 (.read 0) 3)
  | ⟨3, _⟩ => (.branch (.disj (.constant false) (.disj (.read 1) (.constant true))) 0 1)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨5, _⟩ => (.branch (.conj (.read 1) (.read 0)) 3 3)
  | ⟨6, _⟩ => .halt
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w354 : LocalSimulation new_w354 old_w354 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w354 old_w354 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w354 old_w354 ⟨1, by decide⟩ from pc_fuse _ _ _ 2 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w354 old_w354 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w354 old_w354 ⟨3, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w354 old_w354 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w354 old_w354 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w354 old_w354 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w354 {r : Nat} (right : Program 2 r) (roots : List (Config 2 7 r)) (el er : Bool)
    {s : Config 2 7 r} (h : Reach (⟨new_w354, right, roots, el, er⟩ : Network 2 7 r) s) :
    Reach (⟨old_w354, right, roots, el, er⟩ : Network 2 7 r) s :=
  reach_refinement ⟨new_w354, right, roots, el, er⟩ ⟨old_w354, right, roots, el, er⟩ sim_w354
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w354l : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 6)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 1) 0 (.read 0) 3 4)
  | ⟨2, _⟩ => (.write 0 (.read 0) 3)
  | ⟨3, _⟩ => (.atomicTestWrite (.disj (.constant false) (.disj (.read 1) (.constant true))) 0 (.read 1) 6 1)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨5, _⟩ => (.branch (.conj (.read 1) (.read 0)) 3 3)
  | ⟨6, _⟩ => .halt
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w354l : Program 2 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 1) 6)
  | ⟨1, _⟩ => (.branch (.read 1) 2 4)
  | ⟨2, _⟩ => (.write 0 (.read 0) 3)
  | ⟨3, _⟩ => (.branch (.disj (.constant false) (.disj (.read 1) (.constant true))) 0 1)
  | ⟨4, _⟩ => (.jump 2)
  | ⟨5, _⟩ => (.branch (.conj (.read 1) (.read 0)) 3 3)
  | ⟨6, _⟩ => .halt
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w354l : LocalSimulation new_w354l old_w354l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w354l old_w354l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 1) 6 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w354l old_w354l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.read 1) 0 (.read 0) 3 4 2 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w354l old_w354l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.read 0) 3 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w354l old_w354l ⟨3, by decide⟩ from learned_3_general _ _ 3 (.disj (.constant false) (.disj (.read 1) (.constant true))) 0 (.read 1) 6 1 0 rfl rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w354l old_w354l ⟨4, by decide⟩ from learned_2_general _ _ 4 2 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w354l old_w354l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.conj (.read 1) (.read 0)) 3 3 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w354l old_w354l ⟨6, by decide⟩ from learned_4_general _ _ 6 rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w354l {r : Nat} (right : Program 2 r) (roots : List (Config 2 7 r)) (el er : Bool)
    {s : Config 2 7 r} (h : Reach (⟨new_w354l, right, roots, el, er⟩ : Network 2 7 r) s) :
    Reach (⟨old_w354l, right, roots, el, er⟩ : Network 2 7 r) s :=
  reach_refinement ⟨new_w354l, right, roots, el, er⟩ ⟨old_w354l, right, roots, el, er⟩ sim_w354l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w356 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 0 1)
  | ⟨1, _⟩ => (.branch (.neg (.read 2)) 0 1)
  | ⟨2, _⟩ => (.write 1 (.disj (.conj (.read 1) (.read 0)) (.read 2)) 1)
  | ⟨3, _⟩ => (.branch (.conj (.read 0) (.read 1)) 2 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w356 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 1 0)
  | ⟨1, _⟩ => (.branch (.neg (.read 2)) 0 1)
  | ⟨2, _⟩ => (.write 1 (.disj (.conj (.read 1) (.read 0)) (.read 2)) 1)
  | ⟨3, _⟩ => (.branch (.conj (.read 0) (.read 1)) 2 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def part_w356 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 0 1)
  | ⟨1, _⟩ => (.branch (.neg (.read 2)) 0 1)
  | ⟨2, _⟩ => (.write 1 (.disj (.conj (.read 1) (.read 0)) (.read 2)) 1)
  | ⟨3, _⟩ => (.branch (.conj (.read 0) (.read 1)) 2 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def netN_w356 : Network 3 4 4 := ⟨new_w356, part_w356, [⟨0, 0, 0⟩], true, true⟩
def netO_w356 : Network 3 4 4 := ⟨old_w356, part_w356, [⟨0, 0, 0⟩], true, true⟩
def reachO_w356 : List (Config 3 4 4) := [⟨0, 0, 0⟩, ⟨0, 1, 0⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w356 :
    Reach netN_w356 (⟨1, 0, 0⟩ : Config 3 4 4) ∧
      ¬ Reach netO_w356 (⟨1, 0, 0⟩ : Config 3 4 4) :=
  ⟨reach_of_trace netN_w356 [⟨0, 0, 0⟩, ⟨1, 0, 0⟩] _ (by decide),
   unreach_of_check netO_w356 reachO_w356 _ (by decide)⟩

def new_w357 : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 4)
  | ⟨1, _⟩ => (.write 0 (.disj (.disj (.read 0) (.read 0)) (.conj (.read 0) (.read 0))) 4)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.branch (.constant false) 2 5)
  | ⟨4, _⟩ => (.write 0 (.read 0) 3)
  | ⟨5, _⟩ => (.jump 2)
  | ⟨6, _⟩ => (.atomicTestWrite (.disj (.disj (.read 0) (.constant true)) (.disj (.read 0) (.read 0))) 0 (.read 0) 4 1)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w357 : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 4)
  | ⟨1, _⟩ => (.write 0 (.disj (.disj (.read 0) (.read 0)) (.conj (.read 0) (.read 0))) 4)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.branch (.constant false) 2 5)
  | ⟨4, _⟩ => (.write 0 (.read 0) 3)
  | ⟨5, _⟩ => (.jump 2)
  | ⟨6, _⟩ => (.branch (.disj (.disj (.read 0) (.constant true)) (.disj (.read 0) (.read 0))) 0 1)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w357 : LocalSimulation new_w357 old_w357 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w357 old_w357 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w357 old_w357 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w357 old_w357 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w357 old_w357 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w357 old_w357 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w357 old_w357 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w357 old_w357 ⟨6, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w357 {r : Nat} (right : Program 1 r) (roots : List (Config 1 7 r)) (el er : Bool)
    {s : Config 1 7 r} (h : Reach (⟨new_w357, right, roots, el, er⟩ : Network 1 7 r) s) :
    Reach (⟨old_w357, right, roots, el, er⟩ : Network 1 7 r) s :=
  reach_refinement ⟨new_w357, right, roots, el, er⟩ ⟨old_w357, right, roots, el, er⟩ sim_w357
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w357l : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 4)
  | ⟨1, _⟩ => (.write 0 (.disj (.disj (.read 0) (.read 0)) (.conj (.read 0) (.read 0))) 4)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.branch (.constant false) 2 5)
  | ⟨4, _⟩ => (.write 0 (.read 0) 3)
  | ⟨5, _⟩ => (.jump 2)
  | ⟨6, _⟩ => (.atomicTestWrite (.disj (.disj (.read 0) (.constant true)) (.disj (.read 0) (.read 0))) 0 (.read 0) 4 1)
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w357l : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 4)
  | ⟨1, _⟩ => (.write 0 (.disj (.disj (.read 0) (.read 0)) (.conj (.read 0) (.read 0))) 4)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.branch (.constant false) 2 5)
  | ⟨4, _⟩ => (.write 0 (.read 0) 3)
  | ⟨5, _⟩ => (.jump 2)
  | ⟨6, _⟩ => (.branch (.disj (.disj (.read 0) (.constant true)) (.disj (.read 0) (.read 0))) 0 1)
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w357l : LocalSimulation new_w357l old_w357l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w357l old_w357l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 0) 4 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w357l old_w357l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.disj (.disj (.read 0) (.read 0)) (.conj (.read 0) (.read 0))) 4 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w357l old_w357l ⟨2, by decide⟩ from learned_2_general _ _ 2 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w357l old_w357l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.constant false) 2 5 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w357l old_w357l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.read 0) 3 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w357l old_w357l ⟨5, by decide⟩ from learned_2_general _ _ 5 2 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w357l old_w357l ⟨6, by decide⟩ from learned_3_general _ _ 6 (.disj (.disj (.read 0) (.constant true)) (.disj (.read 0) (.read 0))) 0 (.read 0) 4 1 0 rfl rfl rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w357l {r : Nat} (right : Program 1 r) (roots : List (Config 1 7 r)) (el er : Bool)
    {s : Config 1 7 r} (h : Reach (⟨new_w357l, right, roots, el, er⟩ : Network 1 7 r) s) :
    Reach (⟨old_w357l, right, roots, el, er⟩ : Network 1 7 r) s :=
  reach_refinement ⟨new_w357l, right, roots, el, er⟩ ⟨old_w357l, right, roots, el, er⟩ sim_w357l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w358 : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.neg (.read 0))) 6 2)
  | ⟨1, _⟩ => (.branch (.neg (.read 0)) 5 3)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 0) (.conj (.read 0) (.read 0))) 2)
  | ⟨3, _⟩ => (.jump 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 6)
  | ⟨5, _⟩ => (.branch (.disj (.conj (.read 0) (.read 0)) (.read 0)) 2 0)
  | ⟨6, _⟩ => .halt
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w358 : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.neg (.read 0))) 6 2)
  | ⟨1, _⟩ => (.branch (.neg (.read 0)) 5 3)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 0) (.conj (.read 0) (.read 0))) 2)
  | ⟨3, _⟩ => (.jump 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 6)
  | ⟨5, _⟩ => (.branch (.disj (.conj (.read 0) (.read 0)) (.read 0)) 2 0)
  | ⟨6, _⟩ => .halt
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w358 : LocalSimulation new_w358 old_w358 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w358 old_w358 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w358 old_w358 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w358 old_w358 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w358 old_w358 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w358 old_w358 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w358 old_w358 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w358 old_w358 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w358 {r : Nat} (right : Program 1 r) (roots : List (Config 1 7 r)) (el er : Bool)
    {s : Config 1 7 r} (h : Reach (⟨new_w358, right, roots, el, er⟩ : Network 1 7 r) s) :
    Reach (⟨old_w358, right, roots, el, er⟩ : Network 1 7 r) s :=
  reach_refinement ⟨new_w358, right, roots, el, er⟩ ⟨old_w358, right, roots, el, er⟩ sim_w358
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w358l : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.neg (.read 0))) 6 2)
  | ⟨1, _⟩ => (.branch (.neg (.read 0)) 5 3)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 0) (.conj (.read 0) (.read 0))) 2)
  | ⟨3, _⟩ => (.jump 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 6)
  | ⟨5, _⟩ => (.branch (.disj (.conj (.read 0) (.read 0)) (.read 0)) 2 0)
  | ⟨6, _⟩ => .halt
  | ⟨n + 7, h⟩ => absurd h (by omega)

def old_w358l : Program 1 7 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.neg (.read 0))) 6 2)
  | ⟨1, _⟩ => (.branch (.neg (.read 0)) 5 3)
  | ⟨2, _⟩ => (.write 0 (.conj (.read 0) (.conj (.read 0) (.read 0))) 2)
  | ⟨3, _⟩ => (.jump 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 6)
  | ⟨5, _⟩ => (.branch (.disj (.conj (.read 0) (.read 0)) (.read 0)) 2 0)
  | ⟨6, _⟩ => .halt
  | ⟨n + 7, h⟩ => absurd h (by omega)

theorem sim_w358l : LocalSimulation new_w358l old_w358l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w358l old_w358l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.neg (.neg (.read 0))) 6 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w358l old_w358l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.neg (.read 0)) 5 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w358l old_w358l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.conj (.read 0) (.conj (.read 0) (.read 0))) 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w358l old_w358l ⟨3, by decide⟩ from learned_2_general _ _ 3 0 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w358l old_w358l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.read 0) 6 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w358l old_w358l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.disj (.conj (.read 0) (.read 0)) (.read 0)) 2 0 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w358l old_w358l ⟨6, by decide⟩ from learned_4_general _ _ 6 rfl)
    | ⟨n + 7, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w358l {r : Nat} (right : Program 1 r) (roots : List (Config 1 7 r)) (el er : Bool)
    {s : Config 1 7 r} (h : Reach (⟨new_w358l, right, roots, el, er⟩ : Network 1 7 r) s) :
    Reach (⟨old_w358l, right, roots, el, er⟩ : Network 1 7 r) s :=
  reach_refinement ⟨new_w358l, right, roots, el, er⟩ ⟨old_w358l, right, roots, el, er⟩ sim_w358l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w361 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.conj (.read 1) (.constant false)) (.read 1)) 1 4)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.branch (.read 0) 5 6)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.jump 3)
  | ⟨5, _⟩ => (.write 1 (.conj (.disj (.read 0) (.read 0)) (.neg (.read 1))) 2)
  | ⟨6, _⟩ => (.write 1 (.disj (.read 0) (.read 1)) 1)
  | ⟨7, _⟩ => (.write 1 (.read 0) 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w361 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.conj (.read 1) (.constant false)) (.read 1)) 1 4)
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => (.branch (.read 0) 5 6)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.jump 3)
  | ⟨5, _⟩ => (.write 1 (.conj (.disj (.read 0) (.read 0)) (.neg (.read 1))) 2)
  | ⟨6, _⟩ => (.write 1 (.disj (.read 0) (.read 1)) 1)
  | ⟨7, _⟩ => (.write 1 (.read 0) 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w361 : LocalSimulation new_w361 old_w361 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w361 old_w361 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w361 old_w361 ⟨1, by decide⟩ from pc_thread _ _ _ 4 _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w361 old_w361 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w361 old_w361 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w361 old_w361 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w361 old_w361 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w361 old_w361 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w361 old_w361 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w361 {r : Nat} (right : Program 2 r) (roots : List (Config 2 8 r)) (el er : Bool)
    {s : Config 2 8 r} (h : Reach (⟨new_w361, right, roots, el, er⟩ : Network 2 8 r) s) :
    Reach (⟨old_w361, right, roots, el, er⟩ : Network 2 8 r) s :=
  reach_refinement ⟨new_w361, right, roots, el, er⟩ ⟨old_w361, right, roots, el, er⟩ sim_w361
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w361l : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.conj (.read 1) (.constant false)) (.read 1)) 1 4)
  | ⟨1, _⟩ => (.jump 3)
  | ⟨2, _⟩ => (.branch (.read 0) 5 6)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.jump 3)
  | ⟨5, _⟩ => (.write 1 (.conj (.disj (.read 0) (.read 0)) (.neg (.read 1))) 2)
  | ⟨6, _⟩ => (.write 1 (.disj (.read 0) (.read 1)) 1)
  | ⟨7, _⟩ => (.write 1 (.read 0) 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w361l : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.disj (.conj (.read 1) (.constant false)) (.read 1)) 1 4)
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => (.branch (.read 0) 5 6)
  | ⟨3, _⟩ => .halt
  | ⟨4, _⟩ => (.jump 3)
  | ⟨5, _⟩ => (.write 1 (.conj (.disj (.read 0) (.read 0)) (.neg (.read 1))) 2)
  | ⟨6, _⟩ => (.write 1 (.disj (.read 0) (.read 1)) 1)
  | ⟨7, _⟩ => (.write 1 (.read 0) 7)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w361l : LocalSimulation new_w361l old_w361l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w361l old_w361l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.disj (.conj (.read 1) (.constant false)) (.read 1)) 1 4 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w361l old_w361l ⟨1, by decide⟩ from learned_14_general _ _ 1 3 4 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w361l old_w361l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.read 0) 5 6 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w361l old_w361l ⟨3, by decide⟩ from learned_4_general _ _ 3 rfl)
    | ⟨4, _⟩ => (show PcSim new_w361l old_w361l ⟨4, by decide⟩ from learned_2_general _ _ 4 3 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w361l old_w361l ⟨5, by decide⟩ from learned_0_general _ _ 5 1 (.conj (.disj (.read 0) (.read 0)) (.neg (.read 1))) 2 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w361l old_w361l ⟨6, by decide⟩ from learned_0_general _ _ 6 1 (.disj (.read 0) (.read 1)) 1 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w361l old_w361l ⟨7, by decide⟩ from learned_0_general _ _ 7 1 (.read 0) 7 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w361l {r : Nat} (right : Program 2 r) (roots : List (Config 2 8 r)) (el er : Bool)
    {s : Config 2 8 r} (h : Reach (⟨new_w361l, right, roots, el, er⟩ : Network 2 8 r) s) :
    Reach (⟨old_w361l, right, roots, el, er⟩ : Network 2 8 r) s :=
  reach_refinement ⟨new_w361l, right, roots, el, er⟩ ⟨old_w361l, right, roots, el, er⟩ sim_w361l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w365 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 6)
  | ⟨1, _⟩ => (.branch (.read 1) 6 5)
  | ⟨2, _⟩ => (.branch (.disj (.read 1) (.constant false)) 6 0)
  | ⟨3, _⟩ => (.write 0 (.neg (.conj (.constant false) (.read 0))) 3)
  | ⟨4, _⟩ => (.write 0 (.read 0) 3)
  | ⟨5, _⟩ => (.write 1 (.disj (.read 1) (.disj (.read 1) (.read 1))) 3)
  | ⟨6, _⟩ => (.atomicTestWrite (.read 0) 0 (.neg (.conj (.constant false) (.read 0))) 3 3)
  | ⟨7, _⟩ => (.write 1 (.read 1) 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w365 : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 6)
  | ⟨1, _⟩ => (.branch (.read 1) 6 5)
  | ⟨2, _⟩ => (.branch (.disj (.read 1) (.constant false)) 6 0)
  | ⟨3, _⟩ => (.write 0 (.neg (.conj (.constant false) (.read 0))) 3)
  | ⟨4, _⟩ => (.write 0 (.read 0) 3)
  | ⟨5, _⟩ => (.write 1 (.disj (.read 1) (.disj (.read 1) (.read 1))) 3)
  | ⟨6, _⟩ => (.branch (.read 0) 3 3)
  | ⟨7, _⟩ => (.write 1 (.read 1) 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w365 : LocalSimulation new_w365 old_w365 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w365 old_w365 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w365 old_w365 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w365 old_w365 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w365 old_w365 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w365 old_w365 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w365 old_w365 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w365 old_w365 ⟨6, by decide⟩ from pc_fuse _ _ _ 3 _ _ _ _ _ rfl rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w365 old_w365 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w365 {r : Nat} (right : Program 2 r) (roots : List (Config 2 8 r)) (el er : Bool)
    {s : Config 2 8 r} (h : Reach (⟨new_w365, right, roots, el, er⟩ : Network 2 8 r) s) :
    Reach (⟨old_w365, right, roots, el, er⟩ : Network 2 8 r) s :=
  reach_refinement ⟨new_w365, right, roots, el, er⟩ ⟨old_w365, right, roots, el, er⟩ sim_w365
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w365l : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 6)
  | ⟨1, _⟩ => (.branch (.read 1) 6 5)
  | ⟨2, _⟩ => (.branch (.disj (.read 1) (.constant false)) 6 0)
  | ⟨3, _⟩ => (.write 0 (.neg (.conj (.constant false) (.read 0))) 3)
  | ⟨4, _⟩ => (.write 0 (.read 0) 3)
  | ⟨5, _⟩ => (.write 1 (.disj (.read 1) (.disj (.read 1) (.read 1))) 3)
  | ⟨6, _⟩ => (.atomicTestWrite (.read 0) 0 (.neg (.conj (.constant false) (.read 0))) 3 3)
  | ⟨7, _⟩ => (.write 1 (.read 1) 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w365l : Program 2 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 6)
  | ⟨1, _⟩ => (.branch (.read 1) 6 5)
  | ⟨2, _⟩ => (.branch (.disj (.read 1) (.constant false)) 6 0)
  | ⟨3, _⟩ => (.write 0 (.neg (.conj (.constant false) (.read 0))) 3)
  | ⟨4, _⟩ => (.write 0 (.read 0) 3)
  | ⟨5, _⟩ => (.write 1 (.disj (.read 1) (.disj (.read 1) (.read 1))) 3)
  | ⟨6, _⟩ => (.branch (.read 0) 3 3)
  | ⟨7, _⟩ => (.write 1 (.read 1) 2)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w365l : LocalSimulation new_w365l old_w365l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w365l old_w365l ⟨0, by decide⟩ from learned_2_general _ _ 0 6 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w365l old_w365l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.read 1) 6 5 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w365l old_w365l ⟨2, by decide⟩ from learned_1_general _ _ 2 (.disj (.read 1) (.constant false)) 6 0 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w365l old_w365l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.neg (.conj (.constant false) (.read 0))) 3 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w365l old_w365l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.read 0) 3 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w365l old_w365l ⟨5, by decide⟩ from learned_0_general _ _ 5 1 (.disj (.read 1) (.disj (.read 1) (.read 1))) 3 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w365l old_w365l ⟨6, by decide⟩ from learned_3_general _ _ 6 (.read 0) 0 (.neg (.conj (.constant false) (.read 0))) 3 3 3 rfl rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w365l old_w365l ⟨7, by decide⟩ from learned_0_general _ _ 7 1 (.read 1) 2 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w365l {r : Nat} (right : Program 2 r) (roots : List (Config 2 8 r)) (el er : Bool)
    {s : Config 2 8 r} (h : Reach (⟨new_w365l, right, roots, el, er⟩ : Network 2 8 r) s) :
    Reach (⟨old_w365l, right, roots, el, er⟩ : Network 2 8 r) s :=
  reach_refinement ⟨new_w365l, right, roots, el, er⟩ ⟨old_w365l, right, roots, el, er⟩ sim_w365l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w371 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.read 2) 1)
  | ⟨1, _⟩ => (.branch (.read 0) 5 3)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.jump 2)
  | ⟨4, _⟩ => (.write 2 (.read 1) 5)
  | ⟨5, _⟩ => (.branch (.neg (.disj (.read 1) (.read 1))) 2 7)
  | ⟨6, _⟩ => (.jump 4)
  | ⟨7, _⟩ => (.branch (.read 1) 7 3)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w371 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.read 2) 1)
  | ⟨1, _⟩ => (.branch (.read 0) 5 3)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.jump 1)
  | ⟨4, _⟩ => (.write 2 (.read 1) 5)
  | ⟨5, _⟩ => (.branch (.neg (.disj (.read 1) (.read 1))) 2 7)
  | ⟨6, _⟩ => (.jump 4)
  | ⟨7, _⟩ => (.branch (.read 1) 7 3)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def part_w371 : Program 3 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.read 2) 1)
  | ⟨1, _⟩ => (.branch (.read 0) 5 3)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.jump 2)
  | ⟨4, _⟩ => (.write 2 (.read 1) 5)
  | ⟨5, _⟩ => (.branch (.neg (.disj (.read 1) (.read 1))) 2 7)
  | ⟨6, _⟩ => (.jump 4)
  | ⟨7, _⟩ => (.branch (.read 1) 7 3)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def netN_w371 : Network 3 8 8 := ⟨new_w371, part_w371, [⟨0, 0, 0⟩], true, true⟩
def netO_w371 : Network 3 8 8 := ⟨old_w371, part_w371, [⟨0, 0, 0⟩], true, true⟩
def reachO_w371 : List (Config 3 8 8) := [⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 2, 0⟩, ⟨0, 3, 0⟩, ⟨1, 0, 0⟩, ⟨1, 1, 0⟩, ⟨1, 2, 0⟩, ⟨1, 3, 0⟩, ⟨3, 0, 0⟩, ⟨3, 1, 0⟩, ⟨3, 2, 0⟩, ⟨3, 3, 0⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w371 :
    Reach netN_w371 (⟨2, 0, 0⟩ : Config 3 8 8) ∧
      ¬ Reach netO_w371 (⟨2, 0, 0⟩ : Config 3 8 8) :=
  ⟨reach_of_trace netN_w371 [⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨3, 0, 0⟩, ⟨2, 0, 0⟩] _ (by decide),
   unreach_of_check netO_w371 reachO_w371 _ (by decide)⟩

def new_w372 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.read 0) 3)
  | ⟨3, _⟩ => (.write 0 (.read 0) 6)
  | ⟨4, _⟩ => (.atomicTestWrite (.disj (.read 0) (.neg (.read 0))) 0 (.read 0) 3 7)
  | ⟨5, _⟩ => (.write 0 (.constant true) 4)
  | ⟨6, _⟩ => (.write 0 (.neg (.read 0)) 5)
  | ⟨7, _⟩ => (.write 0 (.read 0) 5)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w372 : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.read 0) 3)
  | ⟨3, _⟩ => (.write 0 (.read 0) 6)
  | ⟨4, _⟩ => (.branch (.disj (.read 0) (.neg (.read 0))) 2 7)
  | ⟨5, _⟩ => (.write 0 (.constant true) 4)
  | ⟨6, _⟩ => (.write 0 (.neg (.read 0)) 5)
  | ⟨7, _⟩ => (.write 0 (.read 0) 5)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w372 : LocalSimulation new_w372 old_w372 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w372 old_w372 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w372 old_w372 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w372 old_w372 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w372 old_w372 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w372 old_w372 ⟨4, by decide⟩ from pc_fuse _ _ _ 2 _ _ _ _ _ rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w372 old_w372 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨6, _⟩ => (show PcSim new_w372 old_w372 ⟨6, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨7, _⟩ => (show PcSim new_w372 old_w372 ⟨7, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w372 {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w372, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w372, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w372, right, roots, el, er⟩ ⟨old_w372, right, roots, el, er⟩ sim_w372
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w372l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.read 0) 3)
  | ⟨3, _⟩ => (.write 0 (.read 0) 6)
  | ⟨4, _⟩ => (.atomicTestWrite (.disj (.read 0) (.neg (.read 0))) 0 (.read 0) 3 7)
  | ⟨5, _⟩ => (.write 0 (.constant true) 4)
  | ⟨6, _⟩ => (.write 0 (.neg (.read 0)) 5)
  | ⟨7, _⟩ => (.write 0 (.read 0) 5)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_w372l : Program 1 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.read 0)) 1)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.read 0) 3)
  | ⟨3, _⟩ => (.write 0 (.read 0) 6)
  | ⟨4, _⟩ => (.branch (.disj (.read 0) (.neg (.read 0))) 2 7)
  | ⟨5, _⟩ => (.write 0 (.constant true) 4)
  | ⟨6, _⟩ => (.write 0 (.neg (.read 0)) 5)
  | ⟨7, _⟩ => (.write 0 (.read 0) 5)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_w372l : LocalSimulation new_w372l old_w372l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w372l old_w372l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.neg (.read 0)) 1 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w372l old_w372l ⟨1, by decide⟩ from learned_4_general _ _ 1 rfl)
    | ⟨2, _⟩ => (show PcSim new_w372l old_w372l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.read 0) 3 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w372l old_w372l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.read 0) 6 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w372l old_w372l ⟨4, by decide⟩ from learned_3_general _ _ 4 (.disj (.read 0) (.neg (.read 0))) 0 (.read 0) 3 7 2 rfl rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w372l old_w372l ⟨5, by decide⟩ from learned_0_general _ _ 5 0 (.constant true) 4 rfl rfl)
    | ⟨6, _⟩ => (show PcSim new_w372l old_w372l ⟨6, by decide⟩ from learned_0_general _ _ 6 0 (.neg (.read 0)) 5 rfl rfl)
    | ⟨7, _⟩ => (show PcSim new_w372l old_w372l ⟨7, by decide⟩ from learned_0_general _ _ 7 0 (.read 0) 5 rfl rfl)
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w372l {r : Nat} (right : Program 1 r) (roots : List (Config 1 8 r)) (el er : Bool)
    {s : Config 1 8 r} (h : Reach (⟨new_w372l, right, roots, el, er⟩ : Network 1 8 r) s) :
    Reach (⟨old_w372l, right, roots, el, er⟩ : Network 1 8 r) s :=
  reach_refinement ⟨new_w372l, right, roots, el, er⟩ ⟨old_w372l, right, roots, el, er⟩ sim_w372l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w376 : Program 3 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 2) 2 (.neg (.neg (.read 1))) 3 0)
  | ⟨2, _⟩ => (.write 2 (.neg (.neg (.read 1))) 3)
  | ⟨3, _⟩ => (.branch (.read 2) 3 3)
  | ⟨4, _⟩ => (.write 1 (.read 0) 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w376 : Program 3 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.branch (.read 2) 2 0)
  | ⟨2, _⟩ => (.write 2 (.neg (.neg (.read 1))) 3)
  | ⟨3, _⟩ => (.branch (.read 2) 3 3)
  | ⟨4, _⟩ => (.write 1 (.read 0) 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w376 : LocalSimulation new_w376 old_w376 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w376 old_w376 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w376 old_w376 ⟨1, by decide⟩ from pc_fuse _ _ _ 2 _ _ _ _ _ rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w376 old_w376 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w376 old_w376 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w376 old_w376 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w376 {r : Nat} (right : Program 3 r) (roots : List (Config 3 5 r)) (el er : Bool)
    {s : Config 3 5 r} (h : Reach (⟨new_w376, right, roots, el, er⟩ : Network 3 5 r) s) :
    Reach (⟨old_w376, right, roots, el, er⟩ : Network 3 5 r) s :=
  reach_refinement ⟨new_w376, right, roots, el, er⟩ ⟨old_w376, right, roots, el, er⟩ sim_w376
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w376l : Program 3 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.atomicTestWrite (.read 2) 2 (.neg (.neg (.read 1))) 3 0)
  | ⟨2, _⟩ => (.write 2 (.neg (.neg (.read 1))) 3)
  | ⟨3, _⟩ => (.branch (.read 2) 3 3)
  | ⟨4, _⟩ => (.write 1 (.read 0) 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w376l : Program 3 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 3)
  | ⟨1, _⟩ => (.branch (.read 2) 2 0)
  | ⟨2, _⟩ => (.write 2 (.neg (.neg (.read 1))) 3)
  | ⟨3, _⟩ => (.branch (.read 2) 3 3)
  | ⟨4, _⟩ => (.write 1 (.read 0) 3)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w376l : LocalSimulation new_w376l old_w376l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w376l old_w376l ⟨0, by decide⟩ from learned_2_general _ _ 0 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w376l old_w376l ⟨1, by decide⟩ from learned_3_general _ _ 1 (.read 2) 2 (.neg (.neg (.read 1))) 3 0 2 rfl rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w376l old_w376l ⟨2, by decide⟩ from learned_0_general _ _ 2 2 (.neg (.neg (.read 1))) 3 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w376l old_w376l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.read 2) 3 3 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w376l old_w376l ⟨4, by decide⟩ from learned_0_general _ _ 4 1 (.read 0) 3 rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w376l {r : Nat} (right : Program 3 r) (roots : List (Config 3 5 r)) (el er : Bool)
    {s : Config 3 5 r} (h : Reach (⟨new_w376l, right, roots, el, er⟩ : Network 3 5 r) s) :
    Reach (⟨old_w376l, right, roots, el, er⟩ : Network 3 5 r) s :=
  reach_refinement ⟨new_w376l, right, roots, el, er⟩ ⟨old_w376l, right, roots, el, er⟩ sim_w376l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w378 : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => (.write 0 (.conj (.disj (.read 2) (.read 1)) (.read 2)) 3)
  | ⟨3, _⟩ => (.jump 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 1)
  | ⟨5, _⟩ => .halt
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w378 : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => (.write 0 (.conj (.disj (.read 2) (.read 1)) (.read 2)) 3)
  | ⟨3, _⟩ => (.jump 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 1)
  | ⟨5, _⟩ => .halt
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w378 : LocalSimulation new_w378 old_w378 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w378 old_w378 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w378 old_w378 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w378 old_w378 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w378 old_w378 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w378 old_w378 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w378 old_w378 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w378 {r : Nat} (right : Program 3 r) (roots : List (Config 3 6 r)) (el er : Bool)
    {s : Config 3 6 r} (h : Reach (⟨new_w378, right, roots, el, er⟩ : Network 3 6 r) s) :
    Reach (⟨old_w378, right, roots, el, er⟩ : Network 3 6 r) s :=
  reach_refinement ⟨new_w378, right, roots, el, er⟩ ⟨old_w378, right, roots, el, er⟩ sim_w378
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w378l : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => (.write 0 (.conj (.disj (.read 2) (.read 1)) (.read 2)) 3)
  | ⟨3, _⟩ => (.jump 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 1)
  | ⟨5, _⟩ => .halt
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w378l : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => .halt
  | ⟨1, _⟩ => (.jump 4)
  | ⟨2, _⟩ => (.write 0 (.conj (.disj (.read 2) (.read 1)) (.read 2)) 3)
  | ⟨3, _⟩ => (.jump 0)
  | ⟨4, _⟩ => (.write 0 (.read 0) 1)
  | ⟨5, _⟩ => .halt
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w378l : LocalSimulation new_w378l old_w378l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w378l old_w378l ⟨0, by decide⟩ from learned_4_general _ _ 0 rfl)
    | ⟨1, _⟩ => (show PcSim new_w378l old_w378l ⟨1, by decide⟩ from learned_2_general _ _ 1 4 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w378l old_w378l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.conj (.disj (.read 2) (.read 1)) (.read 2)) 3 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w378l old_w378l ⟨3, by decide⟩ from learned_2_general _ _ 3 0 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w378l old_w378l ⟨4, by decide⟩ from learned_0_general _ _ 4 0 (.read 0) 1 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w378l old_w378l ⟨5, by decide⟩ from learned_4_general _ _ 5 rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w378l {r : Nat} (right : Program 3 r) (roots : List (Config 3 6 r)) (el er : Bool)
    {s : Config 3 6 r} (h : Reach (⟨new_w378l, right, roots, el, er⟩ : Network 3 6 r) s) :
    Reach (⟨old_w378l, right, roots, el, er⟩ : Network 3 6 r) s :=
  reach_refinement ⟨new_w378l, right, roots, el, er⟩ ⟨old_w378l, right, roots, el, er⟩ sim_w378l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w380 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.conj (.read 2) (.read 2))) 2)
  | ⟨1, _⟩ => (.write 0 (.disj (.disj (.read 1) (.read 1)) (.read 0)) 1)
  | ⟨2, _⟩ => (.atomicTestWrite (.constant false) 0 (.neg (.conj (.read 2) (.read 2))) 2 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w380 : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.conj (.read 2) (.read 2))) 2)
  | ⟨1, _⟩ => (.write 0 (.disj (.disj (.read 1) (.read 1)) (.read 0)) 1)
  | ⟨2, _⟩ => (.branch (.constant false) 0 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w380 : LocalSimulation new_w380 old_w380 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w380 old_w380 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w380 old_w380 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w380 old_w380 ⟨2, by decide⟩ from pc_fuse _ _ _ 0 _ _ _ _ _ rfl rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w380 {r : Nat} (right : Program 3 r) (roots : List (Config 3 3 r)) (el er : Bool)
    {s : Config 3 3 r} (h : Reach (⟨new_w380, right, roots, el, er⟩ : Network 3 3 r) s) :
    Reach (⟨old_w380, right, roots, el, er⟩ : Network 3 3 r) s :=
  reach_refinement ⟨new_w380, right, roots, el, er⟩ ⟨old_w380, right, roots, el, er⟩ sim_w380
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w380l : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.conj (.read 2) (.read 2))) 2)
  | ⟨1, _⟩ => (.write 0 (.disj (.disj (.read 1) (.read 1)) (.read 0)) 1)
  | ⟨2, _⟩ => (.atomicTestWrite (.constant false) 0 (.neg (.conj (.read 2) (.read 2))) 2 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w380l : Program 3 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.conj (.read 2) (.read 2))) 2)
  | ⟨1, _⟩ => (.write 0 (.disj (.disj (.read 1) (.read 1)) (.read 0)) 1)
  | ⟨2, _⟩ => (.branch (.constant false) 0 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_w380l : LocalSimulation new_w380l old_w380l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w380l old_w380l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.neg (.conj (.read 2) (.read 2))) 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w380l old_w380l ⟨1, by decide⟩ from learned_0_general _ _ 1 0 (.disj (.disj (.read 1) (.read 1)) (.read 0)) 1 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w380l old_w380l ⟨2, by decide⟩ from learned_3_general _ _ 2 (.constant false) 0 (.neg (.conj (.read 2) (.read 2))) 2 0 0 rfl rfl rfl)
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w380l {r : Nat} (right : Program 3 r) (roots : List (Config 3 3 r)) (el er : Bool)
    {s : Config 3 3 r} (h : Reach (⟨new_w380l, right, roots, el, er⟩ : Network 3 3 r) s) :
    Reach (⟨old_w380l, right, roots, el, er⟩ : Network 3 3 r) s :=
  reach_refinement ⟨new_w380l, right, roots, el, er⟩ ⟨old_w380l, right, roots, el, er⟩ sim_w380l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w385 : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.read 0) 1 (.read 1) 4 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.write 0 (.conj (.read 0) (.neg (.read 1))) 2)
  | ⟨4, _⟩ => (.write 1 (.read 1) 4)
  | ⟨5, _⟩ => (.branch (.read 1) 3 1)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w385 : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 4 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.write 0 (.conj (.read 0) (.neg (.read 1))) 2)
  | ⟨4, _⟩ => (.write 1 (.read 1) 4)
  | ⟨5, _⟩ => (.branch (.read 1) 3 1)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w385 : LocalSimulation new_w385 old_w385 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w385 old_w385 ⟨0, by decide⟩ from pc_fuse _ _ _ 4 _ _ _ _ _ rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w385 old_w385 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w385 old_w385 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w385 old_w385 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w385 old_w385 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w385 old_w385 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w385 {r : Nat} (right : Program 2 r) (roots : List (Config 2 6 r)) (el er : Bool)
    {s : Config 2 6 r} (h : Reach (⟨new_w385, right, roots, el, er⟩ : Network 2 6 r) s) :
    Reach (⟨old_w385, right, roots, el, er⟩ : Network 2 6 r) s :=
  reach_refinement ⟨new_w385, right, roots, el, er⟩ ⟨old_w385, right, roots, el, er⟩ sim_w385
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w385l : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.read 0) 1 (.read 1) 4 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.write 0 (.conj (.read 0) (.neg (.read 1))) 2)
  | ⟨4, _⟩ => (.write 1 (.read 1) 4)
  | ⟨5, _⟩ => (.branch (.read 1) 3 1)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w385l : Program 2 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 0) 4 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => .halt
  | ⟨3, _⟩ => (.write 0 (.conj (.read 0) (.neg (.read 1))) 2)
  | ⟨4, _⟩ => (.write 1 (.read 1) 4)
  | ⟨5, _⟩ => (.branch (.read 1) 3 1)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w385l : LocalSimulation new_w385l old_w385l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w385l old_w385l ⟨0, by decide⟩ from learned_3_general _ _ 0 (.read 0) 1 (.read 1) 4 0 4 rfl rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w385l old_w385l ⟨1, by decide⟩ from learned_4_general _ _ 1 rfl)
    | ⟨2, _⟩ => (show PcSim new_w385l old_w385l ⟨2, by decide⟩ from learned_4_general _ _ 2 rfl)
    | ⟨3, _⟩ => (show PcSim new_w385l old_w385l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.conj (.read 0) (.neg (.read 1))) 2 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w385l old_w385l ⟨4, by decide⟩ from learned_0_general _ _ 4 1 (.read 1) 4 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w385l old_w385l ⟨5, by decide⟩ from learned_1_general _ _ 5 (.read 1) 3 1 rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w385l {r : Nat} (right : Program 2 r) (roots : List (Config 2 6 r)) (el er : Bool)
    {s : Config 2 6 r} (h : Reach (⟨new_w385l, right, roots, el, er⟩ : Network 2 6 r) s) :
    Reach (⟨old_w385l, right, roots, el, er⟩ : Network 2 6 r) s :=
  reach_refinement ⟨new_w385l, right, roots, el, er⟩ ⟨old_w385l, right, roots, el, er⟩ sim_w385l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w386 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 2) 1 0)
  | ⟨1, _⟩ => (.write 0 (.constant true) 0)
  | ⟨2, _⟩ => (.atomicTestWrite (.conj (.neg (.read 2)) (.read 1)) 1 (.neg (.read 2)) 2 2)
  | ⟨3, _⟩ => (.write 1 (.neg (.read 2)) 2)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w386 : Program 3 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.read 2) 1 0)
  | ⟨1, _⟩ => (.branch (.read 2) 3 2)
  | ⟨2, _⟩ => (.branch (.conj (.neg (.read 2)) (.read 1)) 3 2)
  | ⟨3, _⟩ => (.write 1 (.neg (.read 2)) 2)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def part_w386 : Program 3 1 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 2 (.constant true) 0)
  | ⟨n + 1, h⟩ => absurd h (by omega)

def netN_w386 : Network 3 4 1 := ⟨new_w386, part_w386, [⟨0, 0, 0⟩], true, true⟩
def netO_w386 : Network 3 4 1 := ⟨old_w386, part_w386, [⟨0, 0, 0⟩], true, true⟩
def reachO_w386 : List (Config 3 4 1) := [⟨0, 0, 0⟩, ⟨0, 0, 4⟩, ⟨1, 0, 4⟩, ⟨2, 0, 4⟩, ⟨3, 0, 4⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w386 :
    Reach netN_w386 (⟨0, 0, 5⟩ : Config 3 4 1) ∧
      ¬ Reach netO_w386 (⟨0, 0, 5⟩ : Config 3 4 1) :=
  ⟨reach_of_trace netN_w386 [⟨0, 0, 0⟩, ⟨0, 0, 4⟩, ⟨1, 0, 4⟩, ⟨0, 0, 5⟩] _ (by decide),
   unreach_of_check netO_w386 reachO_w386 _ (by decide)⟩

def new_w388 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.conj (.read 1) (.read 0))) 2 2)
  | ⟨1, _⟩ => (.write 1 (.disj (.constant false) (.read 1)) 4)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 1 (.read 1) 0)
  | ⟨4, _⟩ => (.write 1 (.disj (.disj (.read 1) (.read 1)) (.read 0)) 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w388 : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.conj (.read 1) (.read 0))) 2 2)
  | ⟨1, _⟩ => (.write 1 (.disj (.constant false) (.read 1)) 4)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 1 (.read 1) 0)
  | ⟨4, _⟩ => (.write 1 (.disj (.disj (.read 1) (.read 1)) (.read 0)) 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w388 : LocalSimulation new_w388 old_w388 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w388 old_w388 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w388 old_w388 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w388 old_w388 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w388 old_w388 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w388 old_w388 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w388 {r : Nat} (right : Program 2 r) (roots : List (Config 2 5 r)) (el er : Bool)
    {s : Config 2 5 r} (h : Reach (⟨new_w388, right, roots, el, er⟩ : Network 2 5 r) s) :
    Reach (⟨old_w388, right, roots, el, er⟩ : Network 2 5 r) s :=
  reach_refinement ⟨new_w388, right, roots, el, er⟩ ⟨old_w388, right, roots, el, er⟩ sim_w388
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w388l : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.conj (.read 1) (.read 0))) 2 2)
  | ⟨1, _⟩ => (.write 1 (.disj (.constant false) (.read 1)) 4)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 1 (.read 1) 0)
  | ⟨4, _⟩ => (.write 1 (.disj (.disj (.read 1) (.read 1)) (.read 0)) 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

def old_w388l : Program 2 5 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.conj (.read 1) (.read 0))) 2 2)
  | ⟨1, _⟩ => (.write 1 (.disj (.constant false) (.read 1)) 4)
  | ⟨2, _⟩ => (.jump 2)
  | ⟨3, _⟩ => (.write 1 (.read 1) 0)
  | ⟨4, _⟩ => (.write 1 (.disj (.disj (.read 1) (.read 1)) (.read 0)) 1)
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem sim_w388l : LocalSimulation new_w388l old_w388l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w388l old_w388l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.neg (.conj (.read 1) (.read 0))) 2 2 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w388l old_w388l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.disj (.constant false) (.read 1)) 4 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w388l old_w388l ⟨2, by decide⟩ from learned_2_general _ _ 2 2 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w388l old_w388l ⟨3, by decide⟩ from learned_0_general _ _ 3 1 (.read 1) 0 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w388l old_w388l ⟨4, by decide⟩ from learned_0_general _ _ 4 1 (.disj (.disj (.read 1) (.read 1)) (.read 0)) 1 rfl rfl)
    | ⟨n + 5, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w388l {r : Nat} (right : Program 2 r) (roots : List (Config 2 5 r)) (el er : Bool)
    {s : Config 2 5 r} (h : Reach (⟨new_w388l, right, roots, el, er⟩ : Network 2 5 r) s) :
    Reach (⟨old_w388l, right, roots, el, er⟩ : Network 2 5 r) s :=
  reach_refinement ⟨new_w388l, right, roots, el, er⟩ ⟨old_w388l, right, roots, el, er⟩ sim_w388l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w389 : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 1)) 3 3)
  | ⟨1, _⟩ => (.write 1 (.neg (.constant false)) 4)
  | ⟨2, _⟩ => (.jump 4)
  | ⟨3, _⟩ => (.write 2 (.constant true) 2)
  | ⟨4, _⟩ => (.write 2 (.conj (.neg (.read 1)) (.conj (.read 2) (.read 2))) 5)
  | ⟨5, _⟩ => .halt
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w389 : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 1)) 3 3)
  | ⟨1, _⟩ => (.write 1 (.neg (.constant false)) 4)
  | ⟨2, _⟩ => (.jump 4)
  | ⟨3, _⟩ => (.write 2 (.constant true) 2)
  | ⟨4, _⟩ => (.write 2 (.conj (.neg (.read 1)) (.conj (.read 2) (.read 2))) 5)
  | ⟨5, _⟩ => .halt
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w389 : LocalSimulation new_w389 old_w389 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w389 old_w389 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w389 old_w389 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w389 old_w389 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w389 old_w389 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w389 old_w389 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w389 old_w389 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w389 {r : Nat} (right : Program 3 r) (roots : List (Config 3 6 r)) (el er : Bool)
    {s : Config 3 6 r} (h : Reach (⟨new_w389, right, roots, el, er⟩ : Network 3 6 r) s) :
    Reach (⟨old_w389, right, roots, el, er⟩ : Network 3 6 r) s :=
  reach_refinement ⟨new_w389, right, roots, el, er⟩ ⟨old_w389, right, roots, el, er⟩ sim_w389
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w389l : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 1)) 3 3)
  | ⟨1, _⟩ => (.write 1 (.neg (.constant false)) 4)
  | ⟨2, _⟩ => (.jump 4)
  | ⟨3, _⟩ => (.write 2 (.constant true) 2)
  | ⟨4, _⟩ => (.write 2 (.conj (.neg (.read 1)) (.conj (.read 2) (.read 2))) 5)
  | ⟨5, _⟩ => .halt
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w389l : Program 3 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 1)) 3 3)
  | ⟨1, _⟩ => (.write 1 (.neg (.constant false)) 4)
  | ⟨2, _⟩ => (.jump 4)
  | ⟨3, _⟩ => (.write 2 (.constant true) 2)
  | ⟨4, _⟩ => (.write 2 (.conj (.neg (.read 1)) (.conj (.read 2) (.read 2))) 5)
  | ⟨5, _⟩ => .halt
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w389l : LocalSimulation new_w389l old_w389l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w389l old_w389l ⟨0, by decide⟩ from learned_1_general _ _ 0 (.neg (.read 1)) 3 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w389l old_w389l ⟨1, by decide⟩ from learned_0_general _ _ 1 1 (.neg (.constant false)) 4 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w389l old_w389l ⟨2, by decide⟩ from learned_2_general _ _ 2 4 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w389l old_w389l ⟨3, by decide⟩ from learned_0_general _ _ 3 2 (.constant true) 2 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w389l old_w389l ⟨4, by decide⟩ from learned_0_general _ _ 4 2 (.conj (.neg (.read 1)) (.conj (.read 2) (.read 2))) 5 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w389l old_w389l ⟨5, by decide⟩ from learned_4_general _ _ 5 rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w389l {r : Nat} (right : Program 3 r) (roots : List (Config 3 6 r)) (el er : Bool)
    {s : Config 3 6 r} (h : Reach (⟨new_w389l, right, roots, el, er⟩ : Network 3 6 r) s) :
    Reach (⟨old_w389l, right, roots, el, er⟩ : Network 3 6 r) s :=
  reach_refinement ⟨new_w389l, right, roots, el, er⟩ ⟨old_w389l, right, roots, el, er⟩ sim_w389l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w390 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.neg (.disj (.conj (.read 0) (.read 0)) (.read 1))) 1)
  | ⟨1, _⟩ => (.branch (.read 1) 1 0)
  | ⟨2, _⟩ => (.atomicTestWrite (.neg (.disj (.read 1) (.constant false))) 0 (.disj (.conj (.read 0) (.read 0)) (.read 1)) 1 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_w390 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.disj (.conj (.read 0) (.read 0)) (.read 1)) 1)
  | ⟨1, _⟩ => (.branch (.read 1) 1 0)
  | ⟨2, _⟩ => (.branch (.neg (.disj (.read 1) (.constant false))) 0 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def part_w390 : Program 2 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.disj (.conj (.read 0) (.read 0)) (.read 1)) 1)
  | ⟨1, _⟩ => (.branch (.read 1) 1 0)
  | ⟨2, _⟩ => (.branch (.neg (.disj (.read 1) (.constant false))) 0 1)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def netN_w390 : Network 2 3 3 := ⟨new_w390, part_w390, [⟨0, 0, 0⟩], true, true⟩
def netO_w390 : Network 2 3 3 := ⟨old_w390, part_w390, [⟨0, 0, 0⟩], true, true⟩
def reachO_w390 : List (Config 2 3 3) := [⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 0, 0⟩, ⟨1, 1, 0⟩]

/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_w390 :
    Reach netN_w390 (⟨0, 0, 1⟩ : Config 2 3 3) ∧
      ¬ Reach netO_w390 (⟨0, 0, 1⟩ : Config 2 3 3) :=
  ⟨reach_of_trace netN_w390 [⟨0, 0, 0⟩, ⟨1, 0, 1⟩, ⟨0, 0, 1⟩] _ (by decide),
   unreach_of_check netO_w390 reachO_w390 _ (by decide)⟩

def new_w393 : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 0)
  | ⟨1, _⟩ => (.branch (.read 0) 2 2)
  | ⟨2, _⟩ => (.write 0 (.disj (.disj (.read 0) (.read 0)) (.read 0)) 1)
  | ⟨3, _⟩ => (.write 0 (.read 0) 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w393 : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 0)
  | ⟨1, _⟩ => (.branch (.read 0) 2 2)
  | ⟨2, _⟩ => (.write 0 (.disj (.disj (.read 0) (.read 0)) (.read 0)) 1)
  | ⟨3, _⟩ => (.write 0 (.read 0) 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w393 : LocalSimulation new_w393 old_w393 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w393 old_w393 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w393 old_w393 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w393 old_w393 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w393 old_w393 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w393 {r : Nat} (right : Program 1 r) (roots : List (Config 1 4 r)) (el er : Bool)
    {s : Config 1 4 r} (h : Reach (⟨new_w393, right, roots, el, er⟩ : Network 1 4 r) s) :
    Reach (⟨old_w393, right, roots, el, er⟩ : Network 1 4 r) s :=
  reach_refinement ⟨new_w393, right, roots, el, er⟩ ⟨old_w393, right, roots, el, er⟩ sim_w393
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w393l : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 0)
  | ⟨1, _⟩ => (.branch (.read 0) 2 2)
  | ⟨2, _⟩ => (.write 0 (.disj (.disj (.read 0) (.read 0)) (.read 0)) 1)
  | ⟨3, _⟩ => (.write 0 (.read 0) 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_w393l : Program 1 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.jump 0)
  | ⟨1, _⟩ => (.branch (.read 0) 2 2)
  | ⟨2, _⟩ => (.write 0 (.disj (.disj (.read 0) (.read 0)) (.read 0)) 1)
  | ⟨3, _⟩ => (.write 0 (.read 0) 1)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_w393l : LocalSimulation new_w393l old_w393l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w393l old_w393l ⟨0, by decide⟩ from learned_2_general _ _ 0 0 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w393l old_w393l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.read 0) 2 2 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w393l old_w393l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.disj (.disj (.read 0) (.read 0)) (.read 0)) 1 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w393l old_w393l ⟨3, by decide⟩ from learned_0_general _ _ 3 0 (.read 0) 1 rfl rfl)
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w393l {r : Nat} (right : Program 1 r) (roots : List (Config 1 4 r)) (el er : Bool)
    {s : Config 1 4 r} (h : Reach (⟨new_w393l, right, roots, el, er⟩ : Network 1 4 r) s) :
    Reach (⟨old_w393l, right, roots, el, er⟩ : Network 1 4 r) s :=
  reach_refinement ⟨new_w393l, right, roots, el, er⟩ ⟨old_w393l, right, roots, el, er⟩ sim_w393l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w396 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 3)
  | ⟨1, _⟩ => (.branch (.conj (.neg (.constant false)) (.constant true)) 0 3)
  | ⟨2, _⟩ => (.write 0 (.read 0) 3)
  | ⟨3, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.disj (.read 0) (.read 0))) 1 5)
  | ⟨4, _⟩ => (.jump 1)
  | ⟨5, _⟩ => (.write 0 (.neg (.read 0)) 0)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w396 : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 3)
  | ⟨1, _⟩ => (.branch (.conj (.neg (.constant false)) (.constant true)) 0 3)
  | ⟨2, _⟩ => (.write 0 (.read 0) 3)
  | ⟨3, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.disj (.read 0) (.read 0))) 1 5)
  | ⟨4, _⟩ => (.jump 1)
  | ⟨5, _⟩ => (.write 0 (.neg (.read 0)) 0)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w396 : LocalSimulation new_w396 old_w396 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w396 old_w396 ⟨0, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨1, _⟩ => (show PcSim new_w396 old_w396 ⟨1, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨2, _⟩ => (show PcSim new_w396 old_w396 ⟨2, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨3, _⟩ => (show PcSim new_w396 old_w396 ⟨3, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨4, _⟩ => (show PcSim new_w396 old_w396 ⟨4, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨5, _⟩ => (show PcSim new_w396 old_w396 ⟨5, by decide⟩ from pc_same _ _ _ rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w396 {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w396, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w396, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w396, right, roots, el, er⟩ ⟨old_w396, right, roots, el, er⟩ sim_w396
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

def new_w396l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 3)
  | ⟨1, _⟩ => (.branch (.conj (.neg (.constant false)) (.constant true)) 0 3)
  | ⟨2, _⟩ => (.write 0 (.read 0) 3)
  | ⟨3, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.disj (.read 0) (.read 0))) 1 5)
  | ⟨4, _⟩ => (.jump 1)
  | ⟨5, _⟩ => (.write 0 (.neg (.read 0)) 0)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_w396l : Program 1 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.write 0 (.read 0) 3)
  | ⟨1, _⟩ => (.branch (.conj (.neg (.constant false)) (.constant true)) 0 3)
  | ⟨2, _⟩ => (.write 0 (.read 0) 3)
  | ⟨3, _⟩ => (.branch (.conj (.conj (.read 0) (.read 0)) (.disj (.read 0) (.read 0))) 1 5)
  | ⟨4, _⟩ => (.jump 1)
  | ⟨5, _⟩ => (.write 0 (.neg (.read 0)) 0)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_w396l : LocalSimulation new_w396l old_w396l :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_w396l old_w396l ⟨0, by decide⟩ from learned_0_general _ _ 0 0 (.read 0) 3 rfl rfl)
    | ⟨1, _⟩ => (show PcSim new_w396l old_w396l ⟨1, by decide⟩ from learned_1_general _ _ 1 (.conj (.neg (.constant false)) (.constant true)) 0 3 rfl rfl)
    | ⟨2, _⟩ => (show PcSim new_w396l old_w396l ⟨2, by decide⟩ from learned_0_general _ _ 2 0 (.read 0) 3 rfl rfl)
    | ⟨3, _⟩ => (show PcSim new_w396l old_w396l ⟨3, by decide⟩ from learned_1_general _ _ 3 (.conj (.conj (.read 0) (.read 0)) (.disj (.read 0) (.read 0))) 1 5 rfl rfl)
    | ⟨4, _⟩ => (show PcSim new_w396l old_w396l ⟨4, by decide⟩ from learned_2_general _ _ 4 1 rfl rfl)
    | ⟨5, _⟩ => (show PcSim new_w396l old_w396l ⟨5, by decide⟩ from learned_0_general _ _ 5 0 (.neg (.read 0)) 0 rfl rfl)
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_w396l {r : Nat} (right : Program 1 r) (roots : List (Config 1 6 r)) (el er : Bool)
    {s : Config 1 6 r} (h : Reach (⟨new_w396l, right, roots, el, er⟩ : Network 1 6 r) s) :
    Reach (⟨old_w396l, right, roots, el, er⟩ : Network 1 6 r) s :=
  reach_refinement ⟨new_w396l, right, roots, el, er⟩ ⟨old_w396l, right, roots, el, er⟩ sim_w396l
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

end Composition.Certificates
