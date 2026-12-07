import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfCall

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

abbrev stringBase (c : PrintCall) := (scratch c).1

theorem SprintfEntry.geometry {c} (h : SprintfEntry c) :
    Region c.mem (stringBase c) 1328 ∧ c.rsp=stringBase c+1320#64 := by
  exact ⟨h.stackRoom.2,by unfold stringBase scratch sprintfFrame; bv_omega⟩

structure SprintfSlots (c : Call) (B : BitVec 64) (m : KernelData) : Prop where
  link : memLoad m (B+1096#64) 64=sprintfPC
  gp : memLoad m (B+1112#64) 32=16
  fp : memLoad m (B+1116#64) 32=48
  overflow : memLoad m (B+1120#64) 64=B+1328#64
  base : memLoad m (B+1128#64) 64=B+1136#64
  first : memLoad m (B+1152#64) 64=word c.args 2
  second : memLoad m (B+1160#64) 64=word c.args 1
  caller : memLoad m (B+1320#64) 64=c.ret

theorem sprintfSlots {c B d} (h : SprintfChild c B d) (fr : Region c.mem B 1328) (sp : c.rsp=B+1320#64) :
    SprintfSlots c B d.mem ∧ KeptBytes c.mem d.mem [(B,1320)] := by
  have scratch : Region c.mem B 1320 := by simpa using fr.sub 0 1320 (by decide) (by decide)
  have link : memLoad c.mem (B+1320#64) 64=c.ret := by unfold Call.ret; rw [sp]
  rw [h.memory]
  unfold sprintfLink sprintfSaved
  constructor
  · constructor <;> scan_simp [fr.hitL,fr.skipL,link]
  · kept_chain scratch

theorem sprintfResume {d : Call} {o : CFG.Output Value KernelData Reg.count} (ret : d.Returns o)
    (pc : d.ret=sprintfPC) (s : List (Frame KernelData)) :
    Thread.ret image (sprintfChildFrame::s) o=.next (sprintfAt 3 Fn.sprintf.b3 o.values o.store s) := by
  have tag := ret.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) pc)
  unfold sprintfChildFrame; rw [Thread.ret_call,tag,ite_eq_left (by decide),Thread.enter_of_func lookupSprintf]; rfl

theorem sprintfFinish {c B d} {mid : CFG.Output Value KernelData Reg.count} (h : SprintfChild c B d)
    (sp : c.rsp=B+1320#64) (ret : c.Returnable) (abi : d.Returns mid)
    (read : Readable mid.store (B+1320#64) 8) (pc : memLoad mid.store (B+1320#64) 64=c.ret) :
    Runs 4 (sprintfAt 3 Fn.sprintf.b3 mid.values mid.store) (fun o =>
      c.Returns o ∧ o.store=mid.store ∧ word o.values 0=word mid.values 0) := by
  have rsp : mid.values[4].get 64=B+1104#64 := by rw [show mid.values[4].get 64=d.rsp+8 from abi.2.1,h.sp]; bv_omega
  have low := ret.2
  apply Scan.Runs.doneK lookupSprintf 4
  · rw [Thread.blockStep_enter lookupSprintf,Fn.sprintf.b3_eval]
    scan_simp [rsp,read,pc,low]; rfl
  · refine ⟨⟨rfl,?_,h.saved.trans abi.2.2⟩,rfl,rfl⟩
    change B+1328#64=c.rsp+8; rw [sp]; bv_omega
  · decide

end ProvableZdr.Llama2c.Musl.Fmt.Print
