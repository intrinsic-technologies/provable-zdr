import ProvableZdr.Llama2c.Musl.Stdio.ReadFileFrame
import ProvableZdr.Llama2c.Musl.Stdio.WriteScratch

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFile
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img ReadRequest StackWords

abbrev linkSlot (c : Call) := slot c (8 : EpilogueSlot)
noncomputable def scratchRanges (c : Call) (buf : Ptr) : List Range :=
  [(linkSlot c,8),(linkSlot c-16,8),(linkSlot c-32,8),(Musl.errnoSlot (prepared c buf) (word c.args 53),4)]

structure Scratch (c : Call) (buf : Ptr) : Prop where
  normal : ∀ u : Regs, word u 4=linkSlot c → word u 53=word c.args 53 → Musl.SyscallRetErrorOk image.code (u,prepared c buf)
  fs : Readable c.mem (word c.args 53) 8
  fsCopy : ∀ r ∈ kernelWrites c buf, Apart c.mem (word c.args 53) 8 r.1 r.2
  fsLink : Apart c.mem (word c.args 53) 8 (linkSlot c) 8
  slots : ∀ i ∈ ([0,8,16,24] : List Nat), ∀ r ∈ scratchRanges c buf, Apart c.mem (c.rsp-BitVec.ofNat 64 i) 8 r.1 r.2
  flags : ∀ r ∈ scratchRanges c buf, Apart c.mem (word c.args 7) 4 r.1 r.2

def Zero (c : Call) (scalar : Bool) (v : Regs) (m : KernelData) (o : CFG.Output Value KernelData Reg.count) : Prop :=
  word o.values 0 = 0 ∧
  memLoad o.store (word c.args 7) 32 = ReadReply.newFlags m (word c.args 7) (decide (Musl.ErrorResult (word v 0))) ∧
  KeptBytes m o.store (ReadReply.activeRanges scalar v m ++ [(word c.args 7,4)]) ∧
  (Musl.ErrorResult (word v 0) → memLoad o.store (Musl.errnoSlot (ReadReply.spilled scalar v m) (word v 53)) 32 =
        (-(word v 0)).setWidth 32) ∧
  (word v 0 = 0 → o.store = memStore (ReadReply.spilled scalar v m) (word c.args 7) (ReadReply.newFlags m (word c.args 7) false))

theorem zero {c buf fd m scalar v} (pre : Input c buf fd) (l : Layout c buf) (h : Scratch c buf) (ret : c.Returnable)
    (a : Across c buf m) (raw : word v 0=0 ∨ Musl.ErrorResult (word v 0)) (reg : ReadReply.Saved c v) :
    ∃ o, ExecWithin image 32 (ReadReply.fromKernel scalar v m) o ∧ c.Returns o ∧ Zero c scalar v m o := by
  let stage := ReadReply.spilled scalar v m
  have fr : KeptBytes m stage [(word v 4-8,8)] := KeptBytes.store _ _ _
  have link := spillSlot reg.sp
  have fs : word v 53=word c.args 53 := congrArg Prod.fst reg.controls
  have errno : Musl.errnoSlot stage (word v 53)=Musl.errnoSlot (prepared c buf) (word c.args 53) := by
    unfold Musl.errnoSlot; rw [fs]
    have same := a.load _ 64 h.fs.1 h.fsCopy
    rw [fr.load (n:=64) h.fs.1 (fun r hr => by
      obtain rfl := List.mem_singleton.mp hr; rw [link]; exact Apart.of_space' a.space h.fsLink),same]
  have view := (fr.space.trans a.space).trans (frame c buf).space.symm
  have ready : ReadReply.NormalizerReady scalar v m := by
    refine ⟨link ▸ a.read (l.room.read 8),link ▸ a.write (l.room.write 8 (by decide)),?_⟩
    intro _ u sp tls
    apply WriteRequest.errnoRoom (h.normal u (sp.trans link) (tls.trans fs)) view
    rw [tls,fs] at *
    exact errno
  have includeRange (r : Range) (mem : r ∈ ReadReply.activeRanges scalar v m) : r ∈ scratchRanges c buf := by
    unfold ReadReply.activeRanges at mem
    split at mem
    · simpa only [ReadReply.normalizerRanges,link,←errno,scratchRanges,stage,linkSlot] using mem
    · obtain rfl := List.mem_singleton.mp mem; rw [link]; exact List.mem_cons_self
  have write : Writable code m (word c.args 7) 4 := a.write (by simpa using pre.file.writeAt 0 4 (by decide) (by decide))
  exact ReadReply.nonpositive_reply c scalar v m raw ready reg (a.room l pre ret) write
    (fun i hi r hr => Apart.of_space' a.space (h.slots i hi r (includeRange r hr)))
    (fun r hr => Apart.of_space' a.space (h.flags r (includeRange r hr)))

end ProvableZdr.Llama2c.Musl.Stdio.ReadFile
