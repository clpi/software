import Composition.Rules

namespace Composition.Scale

open SoftwareIsComposable SharedStatePrograms OperationalSimulation Composition.Rules

set_option maxRecDepth 100000

def new_s16 : Program 16 18 := fun pc => match pc with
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
  | ⟨13, _⟩ => (.write 12 (.neg (.read 12)) 14)
  | ⟨14, _⟩ => (.write 13 (.neg (.read 13)) 15)
  | ⟨15, _⟩ => (.write 14 (.neg (.read 14)) 16)
  | ⟨16, _⟩ => (.write 15 (.neg (.read 15)) 17)
  | ⟨17, _⟩ => (.write 0 (.constant false) 0)
  | ⟨n + 18, h⟩ => absurd h (by omega)

def old_s16 : Program 16 18 := fun pc => match pc with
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
  | ⟨13, _⟩ => (.write 12 (.neg (.read 12)) 14)
  | ⟨14, _⟩ => (.write 13 (.neg (.read 13)) 15)
  | ⟨15, _⟩ => (.write 14 (.neg (.read 14)) 16)
  | ⟨16, _⟩ => (.write 15 (.neg (.read 15)) 17)
  | ⟨17, _⟩ => (.write 0 (.constant false) 0)
  | ⟨n + 18, h⟩ => absurd h (by omega)

theorem sim_s16 : LocalSimulation new_s16 old_s16 :=
  sim_of_pcs _ _ (fun pc => match pc with
    | ⟨0, _⟩ => (show PcSim new_s16 old_s16 ⟨0, by decide⟩ from checkPc_sound _ _ _ 1179648 (by decide))
    | ⟨1, _⟩ => (show PcSim new_s16 old_s16 ⟨1, by decide⟩ from checkPc_sound _ _ _ 1179648 (by decide))
    | ⟨2, _⟩ => (show PcSim new_s16 old_s16 ⟨2, by decide⟩ from checkPc_sound _ _ _ 1179648 (by decide))
    | ⟨3, _⟩ => (show PcSim new_s16 old_s16 ⟨3, by decide⟩ from checkPc_sound _ _ _ 1179648 (by decide))
    | ⟨4, _⟩ => (show PcSim new_s16 old_s16 ⟨4, by decide⟩ from checkPc_sound _ _ _ 1179648 (by decide))
    | ⟨5, _⟩ => (show PcSim new_s16 old_s16 ⟨5, by decide⟩ from checkPc_sound _ _ _ 1179648 (by decide))
    | ⟨6, _⟩ => (show PcSim new_s16 old_s16 ⟨6, by decide⟩ from checkPc_sound _ _ _ 1179648 (by decide))
    | ⟨7, _⟩ => (show PcSim new_s16 old_s16 ⟨7, by decide⟩ from checkPc_sound _ _ _ 1179648 (by decide))
    | ⟨8, _⟩ => (show PcSim new_s16 old_s16 ⟨8, by decide⟩ from checkPc_sound _ _ _ 1179648 (by decide))
    | ⟨9, _⟩ => (show PcSim new_s16 old_s16 ⟨9, by decide⟩ from checkPc_sound _ _ _ 1179648 (by decide))
    | ⟨10, _⟩ => (show PcSim new_s16 old_s16 ⟨10, by decide⟩ from checkPc_sound _ _ _ 1179648 (by decide))
    | ⟨11, _⟩ => (show PcSim new_s16 old_s16 ⟨11, by decide⟩ from checkPc_sound _ _ _ 1179648 (by decide))
    | ⟨12, _⟩ => (show PcSim new_s16 old_s16 ⟨12, by decide⟩ from checkPc_sound _ _ _ 1179648 (by decide))
    | ⟨13, _⟩ => (show PcSim new_s16 old_s16 ⟨13, by decide⟩ from checkPc_sound _ _ _ 1179648 (by decide))
    | ⟨14, _⟩ => (show PcSim new_s16 old_s16 ⟨14, by decide⟩ from checkPc_sound _ _ _ 1179648 (by decide))
    | ⟨15, _⟩ => (show PcSim new_s16 old_s16 ⟨15, by decide⟩ from checkPc_sound _ _ _ 1179648 (by decide))
    | ⟨16, _⟩ => (show PcSim new_s16 old_s16 ⟨16, by decide⟩ from checkPc_sound _ _ _ 1179648 (by decide))
    | ⟨17, _⟩ => (show PcSim new_s16 old_s16 ⟨17, by decide⟩ from checkPc_sound _ _ _ 1179648 (by decide))
    | ⟨n + 18, h⟩ => absurd h (by omega))

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_s16 {r : Nat} (right : Program 16 r) (roots : List (Config 16 18 r)) (el er : Bool)
    {s : Config 16 18 r} (h : Reach (⟨new_s16, right, roots, el, er⟩ : Network 16 18 r) s) :
    Reach (⟨old_s16, right, roots, el, er⟩ : Network 16 18 r) s :=
  reach_refinement ⟨new_s16, right, roots, el, er⟩ ⟨old_s16, right, roots, el, er⟩ sim_s16
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h

end Composition.Scale
