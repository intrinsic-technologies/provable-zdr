import ProvableZdr.Gate.Proof.Machine.Extra.ChildWord

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs X86.Machine Census

/-- The six loads and the stack stores in the straight-line post-dup code
use an eight-byte effective operand. -/
inductive PostAccess
  | reg
  | load (base : Syntax.Reg) (offset : BitVec 64)
  | store (offset : BitVec 64)

def PostAccess.valid : PostAccess → KernelState → Prop
  | .reg, _ => True
  | .load base off, s => Readable s.external (s.regValue base + off) 8
  | .store off, s => (s.regValue .rsp + off).toNat + 8 ≤ LinuxUserProofs.Memory.userLimit ∧
      Accessible .Memory_Write s.external (s.regValue .rsp + off) 8

private theorem postLoad {base off} {pc : BitVec 64} {m : KernelState} (hit : m.RIP = pc)
    (operand : (PostAccess.load base off).valid m) :
    ForAllInputs (fun [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData] [DataModel KernelData] [StackModel KernelData] =>
        DataLoadPre pc (fun s => s.regValue base + off) 8) m :=
  (forAllInputs_dataLoadPre hit).mpr operand

private theorem postStore {off} {pc : BitVec 64} {m : KernelState} (hit : m.RIP = pc)
    (operand : (PostAccess.store off).valid m) :
    ForAllInputs (fun [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData] [DataModel KernelData] [StackModel KernelData] =>
        DataStorePre pc (fun s => s.regValue .rsp + off) 8) m :=
  (forAllInputs_dataStorePre hit).mpr operand

structure PostBodySite (addr : Nat) where
  row : FastEffectSite
  access : PostAccess
  pc : row.pc.toNat = addr := by rfl
  fall : ∀ m, (row.effect m).rip = row.pc + BitVec.ofNat 64 row.bytes.length := by intro; rfl
  member : (row.pc + BitVec.ofNat 64 row.bytes.length).toNat ∈ postPcs := by decide +kernel
  guard : ∀ m, m.RIP = row.pc → access.valid m → row.pre m := by
    intro m hit operand
    first | exact hit | (have h := postLoad hit operand; exact h) | (have h := postStore hit operand; exact h)

open F4011a0P13 in
noncomputable def postBody? : (pc : Nat) → Option (PostBodySite pc)
  | 0x4044bb => some {row := row4044bb, access := .load .rsp 0xc8}
  | 0x4044c3 => some {row := row4044c3, access := .load .rax 0x18}
  | 0x4044c7 => some {row := row4044c7, access := .reg}
  | 0x4044ca => some {row := row4044ca, access := .reg}
  | 0x4044d2 => some {row := row4044d2, access := .reg}
  | 0x4044db => some {row := row4044db, access := .load .rsp 0xc8}
  | 0x4044e3 => some {row := row4044e3, access := .load .rax 0x20}
  | 0x4044e7 => some {row := row4044e7, access := .reg}
  | 0x4044ea => some {row := row4044ea, access := .reg}
  | 0x4044f2 => some {row := row4044f2, access := .reg}
  | 0x4044fb => some {row := row4044fb, access := .store 0x1e0}
  | 0x404507 => some {row := row404507, access := .store 0x1e8}
  | 0x404513 => some {row := row404513, access := .reg}
  | 0x40451b => some {row := row40451b, access := .reg}
  | 0x404525 => some {row := row404525, access := .reg}
  | 0x40452e => some {row := row40452e, access := .store 0x1e8}
  | 0x40453a => some {row := row40453a, access := .store 0x1e0}
  | 0x404546 => some {row := row404546, access := .reg}
  | 0x40454e => some {row := row40454e, access := .reg}
  | 0x404558 => some {row := row404558, access := .reg}
  | 0x404561 => some {row := row404561, access := .store 0x1e0}
  | 0x40456d => some {row := row40456d, access := .store 0x1e8}
  | 0x404579 => some {row := row404579, access := .reg}
  | 0x404581 => some {row := row404581, access := .reg}
  | 0x40458b => some {row := row40458b, access := .reg}
  | 0x404594 => some {row := row404594, access := .reg}
  | 0x40459e => some {row := row40459e, access := .store 0x1e0}
  | 0x4045a6 => some {row := row4045a6, access := .store 0x1e8}
  | 0x4045ae => some {row := row4045ae, access := .reg}
  | 0x4045b6 => some {row := row4045b6, access := .reg}
  | 0x4045c0 => some {row := row4045c0, access := .reg}
  | 0x4045c9 => some {row := row4045c9, access := .reg}
  | 0x4045d3 => some {row := row4045d3, access := .store 0x1e0}
  | 0x4045db => some {row := row4045db, access := .store 0x1e8}
  | 0x4045e3 => some {row := row4045e3, access := .reg}
  | 0x4045eb => some {row := row4045eb, access := .reg}
  | 0x4045f5 => some {row := row4045f5, access := .reg}
  | 0x4045fe => some {row := row4045fe, access := .store 0x1e0}
  | 0x40460a => some {row := row40460a, access := .store 0x1e8}
  | 0x404616 => some {row := row404616, access := .store 0x1f0}
  | 0x404622 => some {row := row404622, access := .store 0x1f8}
  | 0x40462e => some {row := row40462e, access := .store 0x200}
  | 0x40463a => some {row := row40463a, access := .store 0x208}
  | 0x404646 => some {row := row404646, access := .store 0x210}
  | 0x404652 => some {row := row404652, access := .store 0x218}
  | 0x40465e => some {row := row40465e, access := .store 0x220}
  | 0x40466a => some {row := row40466a, access := .store 0x228}
  | 0x404676 => some {row := row404676, access := .store 0x230}
  | 0x404682 => some {row := row404682, access := .store 0x238}
  | 0x40468e => some {row := row40468e, access := .store 0x240}
  | 0x40469a => some {row := row40469a, access := .load .rsp 0xc8}
  | 0x4046a2 => some {row := row4046a2, access := .load .rax 0x10}
  | 0x4046a6 => some {row := row4046a6, access := .reg}
  | 0x4046b3 => some {row := row4046b3, access := .reg}
  | _ => none


/-- Any live post-dup location in the body, after a CPU step that only
changed backing, still realizes the final descriptor stage. -/
theorem post_body_target {s u : KernelState} {tid p backing}
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (frame : u.external = {s.external with backing := backing}) (member : u.RIP.toNat ∈ postPcs) :
    Holds rules tid p (.setup 3) u := by
  have region : ∀ r, taskResume? u tid = some r → InRegion u tid postPcs postWrappers r := by
    intro r hr
    cases Option.some.inj ((live_frame ref frame).symm.trans hr)
    exact .inl ⟨rfl,member⟩
  exact ⟨⟨fun r hr => .inr (.inr ⟨rfl,region r hr⟩),fun _ => unblocked_frame ref frame⟩,
    setup_frame held.2 ref frame (fun r hr => .inr (.inr (.inl ⟨rfl,region r hr⟩)))⟩

/-- Execute any of the 54 straight-line PCs in the child's own image. A
store may update physical backing, while task and descriptor tables persist. -/
theorem post_body_step {s : KernelState} {tid p addr} (site : PostBodySite addr)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (user : s.external.userExecution? tid = some ref) (image : VM.CodeInSpace Img.image s.external ref.task.space)
    (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP.toNat = addr)
    (access : site.access.valid s) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      u.RIP = site.row.pc + BitVec.ofNat 64 site.row.bytes.length ∧
      (site.row.effect (attemptState s i.bits)).Holds s u ∧
      u.external = (applyWrites s (site.row.effect (attemptState s i.bits)).writes).external ∧
      Holds rules tid p (.setup 3) u := by
  have hit := BitVec.toNat_inj.mp (pc.trans site.pc.symm)
  have operand : site.access.valid (attemptState s i.bits) := by
    cases mode : site.access <;> rw [mode] at access <;> exact access
  obtain ⟨u,ran,next,eff,mem⟩ := census_run site.row ref user image i ready hit (site.guard _ hit operand)
  have rip := eff.rip.trans (site.fall _)
  exact ⟨u,ran,next,rip,eff,mem,post_body_target held ref (mem.trans (CallSetup.applyWrites_byteStores _ _))
    (by rw [rip]; exact site.member)⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
