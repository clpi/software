import Composition.Rules

namespace Composition.Scale

open SoftwareIsComposable SharedStatePrograms OperationalSimulation Composition.Rules

set_option maxRecDepth 100000

def new_s12 : Program 12 14 := fun pc => match pc with
  | ⟨0, _⟩ => (.atomicTestWrite (.neg (.read 0)) 0 (.constant true) 2 0)
  | ⟨1, _⟩ => .halt
  | ⟨2, _⟩ => (.write 1 (.neg (.read 1)) 3)
  | ⟨3, _⟩ => (.write 2 (.neg (.read 2)) 4)
  | ⟨4, _⟩ => (.write 3 (.neg (.read 3)) 5)
  | ⟨5, _⟩ => (.write 4 (.neg (.read 4)) 6)
  | ⟨6, _⟩ => (.write 5 (.neg (.read 5)) 7)
  | ⟨7, _⟩ => (.write 6 (.neg (.read 6)) 8)
  | ⟨8, _⟩ => (.write 7 (.neg (.read 7)) 9)
  | ⟨9, _⟩ => (.write 8 (.neg (.read 8)) 10)
  | ⟨10, _⟩ => (.write 9 (.neg (.read 9)) 11)
  | ⟨11, _⟩ => (.write 10 (.neg (.read 10)) 12)
  | ⟨12, _⟩ => (.write 11 (.neg (.read 11)) 13)
  | ⟨13, _⟩ => (.write 0 (.constant false) 0)
  | ⟨n + 14, h⟩ => absurd h (by omega)

def old_s12 : Program 12 14 := fun pc => match pc with
  | ⟨0, _⟩ => (.branch (.neg (.read 0)) 1 0)
  | ⟨1, _⟩ => (.write 0 (.constant true) 2)
  | ⟨2, _⟩ => (.write 1 (.neg (.read 1)) 3)
  | ⟨3, _⟩ => (.write 2 (.neg (.read 2)) 4)
  | ⟨4, _⟩ => (.write 3 (.neg (.read 3)) 5)
  | ⟨5, _⟩ => (.write 4 (.neg (.read 4)) 6)
  | ⟨6, _⟩ => (.write 5 (.neg (.read 5)) 7)
  | ⟨7, _⟩ => (.write 6 (.neg (.read 6)) 8)
  | ⟨8, _⟩ => (.write 7 (.neg (.read 7)) 9)
  | ⟨9, _⟩ => (.write 8 (.neg (.read 8)) 10)
  | ⟨10, _⟩ => (.write 9 (.neg (.read 9)) 11)
  | ⟨11, _⟩ => (.write 10 (.neg (.read 10)) 12)
  | ⟨12, _⟩ => (.write 11 (.neg (.read 11)) 13)
  | ⟨13, _⟩ => (.write 0 (.constant false) 0)
  | ⟨n + 14, h⟩ => absurd h (by omega)

theorem sim_s12 : LocalSimulation new_s12 old_s12 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_s12 old_s12 ⟨0, by decide⟩ from checkPc_sound _ _ _ 57344 (by decide))
    | ⟨1, _⟩ => (show PcSim new_s12 old_s12 ⟨1, by decide⟩ from checkPc_sound _ _ _ 57344 (by decide))
    | ⟨2, _⟩ => (show PcSim new_s12 old_s12 ⟨2, by decide⟩ from checkPc_sound _ _ _ 57344 (by decide))
    | ⟨3, _⟩ => (show PcSim new_s12 old_s12 ⟨3, by decide⟩ from checkPc_sound _ _ _ 57344 (by decide))
    | ⟨4, _⟩ => (show PcSim new_s12 old_s12 ⟨4, by decide⟩ from checkPc_sound _ _ _ 57344 (by decide))
    | ⟨5, _⟩ => (show PcSim new_s12 old_s12 ⟨5, by decide⟩ from checkPc_sound _ _ _ 57344 (by decide))
    | ⟨6, _⟩ => (show PcSim new_s12 old_s12 ⟨6, by decide⟩ from checkPc_sound _ _ _ 57344 (by decide))
    | ⟨7, _⟩ => (show PcSim new_s12 old_s12 ⟨7, by decide⟩ from checkPc_sound _ _ _ 57344 (by decide))
    | ⟨8, _⟩ => (show PcSim new_s12 old_s12 ⟨8, by decide⟩ from checkPc_sound _ _ _ 57344 (by decide))
    | ⟨9, _⟩ => (show PcSim new_s12 old_s12 ⟨9, by decide⟩ from checkPc_sound _ _ _ 57344 (by decide))
    | ⟨10, _⟩ => (show PcSim new_s12 old_s12 ⟨10, by decide⟩ from checkPc_sound _ _ _ 57344 (by decide))
    | ⟨11, _⟩ => (show PcSim new_s12 old_s12 ⟨11, by decide⟩ from checkPc_sound _ _ _ 57344 (by decide))
    | ⟨12, _⟩ => (show PcSim new_s12 old_s12 ⟨12, by decide⟩ from checkPc_sound _ _ _ 57344 (by decide))
    | ⟨13, _⟩ => (show PcSim new_s12 old_s12 ⟨13, by decide⟩ from checkPc_sound _ _ _ 57344 (by decide))
    | ⟨n + 14, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_s12 {r : Nat} (right : Program 12 r) (roots : List (Config 12 14 r)) (el er : Bool)
    {s : Config 12 14 r} (h : Reach (⟨new_s12, right, roots, el, er⟩ : Network 12 14 r) s) :
    Reach (⟨old_s12, right, roots, el, er⟩ : Network 12 14 r) s :=
  reach_refinement ⟨new_s12, right, roots, el, er⟩ ⟨old_s12, right, roots, el, er⟩ sim_s12
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

end Composition.Scale
