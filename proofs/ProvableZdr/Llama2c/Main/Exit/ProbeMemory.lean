import ProvableZdr.Llama2c.Main.Exit.CloseSaved
import ProvableZdr.Llama2c.Main.Exit.ProbeSite

namespace ProvableZdr.Llama2c.Main.Exit
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Musl.Stdio Llama2c.Calls Exit.History

set_option maxRecDepth 20000
set_option maxHeartbeats 1400000

/-- The only changed FILE words before the ordinary writer starts are the
    installed callback and the line-buffering flag. -/
theorem probeMemory {rsp} {c inner : Call} {m} (a : StreamArea rsp c.mem) (sp : c.rsp=rsp-48)
    (file : word c.args 7=stdout) (rep : FileRep c.mem stdout .stdout)
    (hs : m.currentSpace?=(StdoutWrite.installed c).currentSpace?) (hb : m.backing=(StdoutWrite.installed c).backing)
    (child : StdoutWrite.Child c Errno.ENOTTY.result m inner) :
    WriterKept rsp c.mem inner.mem ∧ FileRep inner.mem stdout .stdout ∧
    field inner.mem stdout 40 64 = field c.mem stdout 40 64 ∧
    field inner.mem stdout 56 64 = field c.mem stdout 56 64 ∧ inner.ret=0x40f15a := by
  have access : FileAccess c.mem stdout := ⟨rep.readable,rep.writable,fun x y _ _ => a.window.injective x y trivial trivial⟩
  have f72 : KeptBytes c.mem (StdoutWrite.installed c) [(stdout+72,8)] := by
    unfold StdoutWrite.installed; rw [file]; exact KeptBytes.store _ _ _
  have k72 := WriterKept.frame a f72 (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inl (by decide))
  have old := k72.trans (WriterKept.memory hs hb)
  have mid := a.kept old
  have acc := WriteRequest.fileAccessOfSpace access old.space
  let line := StdoutWrite.lineMode c Errno.ENOTTY.result m
  have f144 : KeptBytes m line [(stdout+144,4)] := by
    change KeptBytes m (StdoutWrite.lineMode c Errno.ENOTTY.result m) _
    unfold StdoutWrite.lineMode; rw [file,ite_eq_right (by decide)]; exact KeptBytes.store _ _ _
  have k144 := WriterKept.frame mid f144 (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inl (by decide))
  have site : c.rsp-32=rsp-80 := by rw [sp,BitVec.sub_sub]; rfl
  have frame : KeptBytes line inner.mem [(rsp-80,8)] := by
    rw [child.memory,StdoutWrite.childStore,site]; exact KeptBytes.store _ _ _
  have lk := WriterKept.frame (mid.kept k144) frame (by
    intro w h; obtain rfl := List.mem_singleton.mp h; exact .inr ⟨80,by decide,by decide,by dsimp; decide,rfl⟩)
  have all := (old.trans k144).trans lk
  have field' (off bits : Nat) (width : 0<bits/8) (fits : off+bits/8≤Musl.Stdio.fileBytes)
      (away : off+bits/8≤72 ∨ 80≤off) (away' : off+bits/8≤144 ∨ 148≤off) :
      field inner.mem stdout off bits = field c.mem stdout off bits := by
    have low := (access.readAt off (bits/8) fits width).1
    have at_ : (stdout+BitVec.ofNat 64 off).toNat=stdout.toNat+off :=
      toNat_add_ofNat rep.readable.1 (by omega : off<Musl.Stdio.fileBytes)
    have small : (stdout+BitVec.ofNat 64 off).toNat+bits/8≤0x419000 := by
      rw [at_]; have bound : stdout.toNat+Musl.Stdio.fileBytes≤0x419000 := by decide
      omega
    have last := frame.load low (by
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact (mid.kept k144).window.outApart (x:=(rsp-80,8)) ⟨Nat.le_trans small (by decide),.inl (Nat.le_trans small a.floor)⟩
        ⟨80,by decide,by dsimp; decide,rfl⟩)
    have mode := f144.load low (by
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact acc.apartAt off _ 144 4 fits (by decide) width (by decide) away')
    have start := f72.load low (by
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact access.apartAt off _ 72 8 fits (by decide) width (by decide) away)
    exact last.trans (mode.trans ((Musl.memLoad_of_memory hs hb _ _).trans start))
  have installed : field inner.mem stdout 72 64=0x40efff := by
    have wr := access.writeAt 72 8 (by decide) (by decide)
    have ini : field (StdoutWrite.installed c) stdout 72 64 = 0x40efff := by
      unfold field StdoutWrite.installed; rw [file]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
    apply Eq.trans _ ((Musl.memLoad_of_memory hs hb _ _).trans ini)
    apply Eq.trans (frame.load (access.readAt 72 8 (by decide) (by decide)).1 ?_) (f144.load wr.1 ?_)
    · intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact (mid.kept k144).window.outApart (x:=(rsp-80,8)) ⟨by decide,.inl (Nat.le_trans (by decide) a.floor)⟩
        ⟨80,by decide,by dsimp; decide,rfl⟩
    · intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact acc.apartAt 72 8 144 4 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have receive : ExitFile.consumed inner.mem stdout := by
    exact (field' 8 64 (by decide) (by decide) (by decide) (by decide)).trans
      ((rep.noPendingRead (.inl rfl)).trans (field' 16 64 (by decide) (by decide) (by decide) (by decide)).symm)
  have rep' : FileRep inner.mem stdout .stdout := by
    refine ⟨rep.nonnull,Musl.Stdio.Exit.readableOfSpace all.space rep.readable,Musl.Stdio.Exit.writableOfSpace all.space rep.writable,
      (field' 120 32 (by decide) (by decide) (by decide) (by decide)).trans rep.descriptor,(field' 168 64 (by decide) (by decide) (by decide) (by decide)).trans rep.getlnUnused,(field' 140 32 (by decide) (by decide) (by decide) (by decide)).trans rep.lock,(fun h => nomatch h),?_,?_,
      (field' 88 64 (by decide) (by decide) (by decide) (by decide)).trans rep.buf,(field' 96 64 (by decide) (by decide) (by decide) (by decide)).trans rep.size,rep.bufLow,Musl.Stdio.Exit.readableOfSpace all.space rep.bufRead,
      Musl.Stdio.Exit.writableOfSpace all.space rep.bufWrite,?_,?_,fun h _ => (h rfl).elim,fun _ => receive⟩ <;>
      first | decide | skip
    · rw [field' 0 32 (by decide) (by decide) (by decide) (by decide)]; exact rep.flags
    · exact ⟨(field' 24 64 (by decide) (by decide) (by decide) (by decide)).trans rep.callbacks.1,
        (field' 80 64 (by decide) (by decide) (by decide) (by decide)).trans rep.callbacks.2.1,
        (field' 64 64 (by decide) (by decide) (by decide) (by decide)).trans rep.callbacks.2.2.1,.inr installed⟩
    · rw [field' 8 64 (by decide) (by decide) (by decide) (by decide),field' 16 64 (by decide) (by decide) (by decide) (by decide)]
      exact rep.readBounds
    · rw [field' 56 64 (by decide) (by decide) (by decide) (by decide),field' 40 64 (by decide) (by decide) (by decide) (by decide),
        field' 32 64 (by decide) (by decide) (by decide) (by decide)]
      exact rep.writeBounds
  refine ⟨all,rep',field' 40 64 (by decide) (by decide) (by decide) (by decide),
    field' 56 64 (by decide) (by decide) (by decide) (by decide),?_⟩
  unfold Call.ret; rw [child.stack,child.memory,StdoutWrite.childStore,site]
  exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ((mid.kept k144).window.writeAt (k:=80) (by decide) (by decide))

end ProvableZdr.Llama2c.Main.Exit
