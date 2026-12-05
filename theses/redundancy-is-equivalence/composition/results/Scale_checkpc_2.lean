import Composition.Rules

namespace Composition.Scale

open SoftwareIsComposable SharedStatePrograms OperationalSimulation Composition.Rules

set_option maxRecDepth 100000

def new_s2 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.constant true) 2 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 1 (.neg (.read 1)) 3)
  | ⟨3, _⟩ => (.write 0 (.constant false) 0)
  | ⟨n + 4, h⟩ => absurd h (by omega)

def old_s2 : Program 2 4 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 0)) 1 0)
  | ⟨1, _⟩ => (.write 0 (.constant true) 2)
  | ⟨2, _⟩ => (.write 1 (.neg (.read 1)) 3)
  | ⟨3, _⟩ => (.write 0 (.constant false) 0)
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem sim_s2 : LocalSimulation new_s2 old_s2 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_s2 old_s2 ⟨0, by decide⟩ from checkPc_sound _ _ _ 16 (by decide))
    | ⟨1, _⟩ => (show PcSim new_s2 old_s2 ⟨1, by decide⟩ from checkPc_sound _ _ _ 16 (by decide))
    | ⟨2, _⟩ => (show PcSim new_s2 old_s2 ⟨2, by decide⟩ from checkPc_sound _ _ _ 16 (by decide))
    | ⟨3, _⟩ => (show PcSim new_s2 old_s2 ⟨3, by decide⟩ from checkPc_sound _ _ _ 16 (by decide))
    | ⟨n + 4, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_s2 {r : Nat} (right : Program 2 r) (roots : List (Config 2 4 r)) (el er : Bool)
    {s : Config 2 4 r} (h : Reach (⟨new_s2, right, roots, el, er⟩ : Network 2 4 r) s) :
    Reach (⟨old_s2, right, roots, el, er⟩ : Network 2 4 r) s :=
  reach_refinement ⟨new_s2, right, roots, el, er⟩ ⟨old_s2, right, roots, el, er⟩ sim_s2
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

end Composition.Scale
