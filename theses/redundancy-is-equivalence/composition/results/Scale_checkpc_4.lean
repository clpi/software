import Composition.Rules

namespace Composition.Scale

open SoftwareIsComposable SharedStatePrograms OperationalSimulation Composition.Rules

set_option maxRecDepth 100000

def new_s4 : Program 4 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.constant true) 2 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 1 (.neg (.read 1)) 3)
  | ⟨3, _⟩ => (.write 2 (.neg (.read 2)) 4)
  | ⟨4, _⟩ => (.write 3 (.neg (.read 3)) 5)
  | ⟨5, _⟩ => (.write 0 (.constant false) 0)
  | ⟨n + 6, h⟩ => absurd h (by omega)

def old_s4 : Program 4 6 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 0)) 1 0)
  | ⟨1, _⟩ => (.write 0 (.constant true) 2)
  | ⟨2, _⟩ => (.write 1 (.neg (.read 1)) 3)
  | ⟨3, _⟩ => (.write 2 (.neg (.read 2)) 4)
  | ⟨4, _⟩ => (.write 3 (.neg (.read 3)) 5)
  | ⟨5, _⟩ => (.write 0 (.constant false) 0)
  | ⟨n + 6, h⟩ => absurd h (by omega)

theorem sim_s4 : LocalSimulation new_s4 old_s4 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_s4 old_s4 ⟨0, by decide⟩ from checkPc_sound _ _ _ 96 (by decide))
    | ⟨1, _⟩ => (show PcSim new_s4 old_s4 ⟨1, by decide⟩ from checkPc_sound _ _ _ 96 (by decide))
    | ⟨2, _⟩ => (show PcSim new_s4 old_s4 ⟨2, by decide⟩ from checkPc_sound _ _ _ 96 (by decide))
    | ⟨3, _⟩ => (show PcSim new_s4 old_s4 ⟨3, by decide⟩ from checkPc_sound _ _ _ 96 (by decide))
    | ⟨4, _⟩ => (show PcSim new_s4 old_s4 ⟨4, by decide⟩ from checkPc_sound _ _ _ 96 (by decide))
    | ⟨5, _⟩ => (show PcSim new_s4 old_s4 ⟨5, by decide⟩ from checkPc_sound _ _ _ 96 (by decide))
    | ⟨n + 6, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_s4 {r : Nat} (right : Program 4 r) (roots : List (Config 4 6 r)) (el er : Bool)
    {s : Config 4 6 r} (h : Reach (⟨new_s4, right, roots, el, er⟩ : Network 4 6 r) s) :
    Reach (⟨old_s4, right, roots, el, er⟩ : Network 4 6 r) s :=
  reach_refinement ⟨new_s4, right, roots, el, er⟩ ⟨old_s4, right, roots, el, er⟩ sim_s4
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

end Composition.Scale
