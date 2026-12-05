import Composition.Rules

namespace Composition.Scale

open SoftwareIsComposable SharedStatePrograms OperationalSimulation Composition.Rules

set_option maxRecDepth 100000

def new_s6 : Program 6 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.constant true) 2 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 1 (.neg (.read 1)) 3)
  | ⟨3, _⟩ => (.write 2 (.neg (.read 2)) 4)
  | ⟨4, _⟩ => (.write 3 (.neg (.read 3)) 5)
  | ⟨5, _⟩ => (.write 4 (.neg (.read 4)) 6)
  | ⟨6, _⟩ => (.write 5 (.neg (.read 5)) 7)
  | ⟨7, _⟩ => (.write 0 (.constant false) 0)
  | ⟨n + 8, h⟩ => absurd h (by omega)

def old_s6 : Program 6 8 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 0)) 1 0)
  | ⟨1, _⟩ => (.write 0 (.constant true) 2)
  | ⟨2, _⟩ => (.write 1 (.neg (.read 1)) 3)
  | ⟨3, _⟩ => (.write 2 (.neg (.read 2)) 4)
  | ⟨4, _⟩ => (.write 3 (.neg (.read 3)) 5)
  | ⟨5, _⟩ => (.write 4 (.neg (.read 4)) 6)
  | ⟨6, _⟩ => (.write 5 (.neg (.read 5)) 7)
  | ⟨7, _⟩ => (.write 0 (.constant false) 0)
  | ⟨n + 8, h⟩ => absurd h (by omega)

theorem sim_s6 : LocalSimulation new_s6 old_s6 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_s6 old_s6 ⟨0, by decide⟩ from checkPc_sound _ _ _ 512 (by decide))
    | ⟨1, _⟩ => (show PcSim new_s6 old_s6 ⟨1, by decide⟩ from checkPc_sound _ _ _ 512 (by decide))
    | ⟨2, _⟩ => (show PcSim new_s6 old_s6 ⟨2, by decide⟩ from checkPc_sound _ _ _ 512 (by decide))
    | ⟨3, _⟩ => (show PcSim new_s6 old_s6 ⟨3, by decide⟩ from checkPc_sound _ _ _ 512 (by decide))
    | ⟨4, _⟩ => (show PcSim new_s6 old_s6 ⟨4, by decide⟩ from checkPc_sound _ _ _ 512 (by decide))
    | ⟨5, _⟩ => (show PcSim new_s6 old_s6 ⟨5, by decide⟩ from checkPc_sound _ _ _ 512 (by decide))
    | ⟨6, _⟩ => (show PcSim new_s6 old_s6 ⟨6, by decide⟩ from checkPc_sound _ _ _ 512 (by decide))
    | ⟨7, _⟩ => (show PcSim new_s6 old_s6 ⟨7, by decide⟩ from checkPc_sound _ _ _ 512 (by decide))
    | ⟨n + 8, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_s6 {r : Nat} (right : Program 6 r) (roots : List (Config 6 8 r)) (el er : Bool)
    {s : Config 6 8 r} (h : Reach (⟨new_s6, right, roots, el, er⟩ : Network 6 8 r) s) :
    Reach (⟨old_s6, right, roots, el, er⟩ : Network 6 8 r) s :=
  reach_refinement ⟨new_s6, right, roots, el, er⟩ ⟨old_s6, right, roots, el, er⟩ sim_s6
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

end Composition.Scale
