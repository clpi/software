import Composition.Rules

namespace Composition.Scale

open SoftwareIsComposable SharedStatePrograms OperationalSimulation Composition.Rules

set_option maxRecDepth 100000

def new_s1 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.constant true) 2 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 0 (.constant false) 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

def old_s1 : Program 1 3 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 0)) 1 0)
  | ⟨1, _⟩ => (.write 0 (.constant true) 2)
  | ⟨2, _⟩ => (.write 0 (.constant false) 0)
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem sim_s1 : LocalSimulation new_s1 old_s1 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_s1 old_s1 ⟨0, by decide⟩ from checkPc_sound _ _ _ 6 (by decide))
    | ⟨1, _⟩ => (show PcSim new_s1 old_s1 ⟨1, by decide⟩ from checkPc_sound _ _ _ 6 (by decide))
    | ⟨2, _⟩ => (show PcSim new_s1 old_s1 ⟨2, by decide⟩ from checkPc_sound _ _ _ 6 (by decide))
    | ⟨n + 3, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_s1 {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r)) (el er : Bool)
    {s : Config 1 3 r} (h : Reach (⟨new_s1, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨old_s1, right, roots, el, er⟩ : Network 1 3 r) s :=
  reach_refinement ⟨new_s1, right, roots, el, er⟩ ⟨old_s1, right, roots, el, er⟩ sim_s1
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

end Composition.Scale
