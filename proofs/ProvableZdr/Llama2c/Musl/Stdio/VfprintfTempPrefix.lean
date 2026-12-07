import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempFormat
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempPrepare

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem Arrived.tty {c core i pc} (reached : Arrived c core i pc) (pty : TtyId) : core.mem.tty? pty=c.mem.tty? pty := by
  obtain ⟨s,t,u,_,en,fn,_,_,steps⟩ := reached
  have left := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr en)
  have right := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr fn)
  have eq := congrArg (fun m : KernelData => m.tty? pty) (stepsN_store steps)
  change u.cursor.store.tty? pty=t.cursor.store.tty? pty at eq
  rwa [left,right] at eq

set_option maxRecDepth 8192 in
theorem freshDrained {c m} (room : FreshRoom .temporary c m) : pending (freshMem .temporary c m) (stream c)=0 := by
  let p := stream c
  let head := modeLink .temporary c (flagsSaved c m)
  let marked := Towrite.markMode head p
  have pre := (temporaryFrame c (flagsSaved c m)).trans (KeptBytes.store _ (coreSlot c) OutputSite.temporary.modePC)
  have mark := Towrite.markFrame head p
  have mode := Towrite.frame head p
  have f := WriteRequest.fileAccessOfSpace room.mode.file pre.space
  have start := WriteRequest.fileAccessOfSpace f mark.space
  have read_ := KeptBytes.store marked (p+8) (0 : BitVec 128)
  let buf := field marked p 88 64
  have win : WriteRequest.Reset (Towrite.win head p) p buf (field marked p 96 64+buf) :=
    WriteRequest.resetWindow (WriteRequest.fileAccessOfSpace start read_.space) _ _
  have ready := WriteRequest.fileAccessOfSpace f mode.space
  have link := KeptBytes.store (Towrite.win head p) (coreSlot c) OutputSite.temporary.pc
  have eq (off : Nat) (hi : off+8≤fileBytes) :
      field (freshMem .temporary c m) p off 64=field (Towrite.win head p) p off 64 := by
    apply link.load (ready.readAt off 8 hi (by decide)).1
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' (mode.space.trans pre.space) (room.mode.file.apartFrame room.mode.apart off 8 hi (by decide)).symm
  change (field _ p 40 64).toNat-(field _ p 56 64).toNat=0
  rw [eq 40 (by decide),eq 56 (by decide),win.pos,win.base]; omega

theorem tempPrefix {dry body B} {a : FormatContext dry body} {d checked core} (s : Session) (at_ : TempAt a d checked core)
    (room : TempRoom B a) (entry : FileRep a.caller.mem (stream a.caller) .stderr) :
    (fileSink s).Emits (stream a.caller) [] a.caller.mem core.mem := by
  obtain ⟨child,dm,arr,parsed,_,_,mem,also⟩ := at_
  have fresh := (room.checked d child dm arr checked parsed).room
  have after_ := freshDrained fresh
  rw [←mem] at after_
  have empty : pending a.caller.mem (stream a.caller)=0 := by
    obtain ⟨base,pos,_⟩|⟨a,b,c,e⟩ := entry.writeBounds
    · unfold pending; rw [pos,base]; rfl
    · change _≤_+0 at e; unfold pending; omega
  change streamContents s (stream a.caller) core.mem=streamContents s (stream a.caller) a.caller.mem++[]
  unfold streamContents; rw [also.tty s.pty,empty,after_]; simp [WriteRequest.chunk]

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
