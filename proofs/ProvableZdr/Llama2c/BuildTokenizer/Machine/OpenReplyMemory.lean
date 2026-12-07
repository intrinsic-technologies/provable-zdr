import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenPrepared
import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticWriterFrame
import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticReplyKernel
import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenMessageFrame
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempRep

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio PipeWrite WriteRequest Vfprintf Llama2c.Calls Composition

/-- Unwind the actual printf pipe reply with the permanent stderr buffer,
the row's FS/RSP, its exit kernel, and its untouched global words. -/
theorem failedOpenReplyMemory {l : Launch} {initial : KernelData} {v : Regs} {s : KernelState}
    {p vf writer : Call} {mid result out : Vfprintf.Out}
    (prepared_ : OpenPrepared initial vf mid.store) (room : Build.OpenFlush vf mid.store)
    (flush : FlushAt vf mid writer) (scratch : Scratch writer)
    (kernel : DiagnosticKernel l initial) (fs : word v 53=0x418078) (self : memLoad initial 0x418078 64=0x418078)
    (regs : RegistersKeptBut [0,2,4,6,7] v p.args) (stack : p.rsp=Build.slot v)
    (past : Print.Arrived p true vf) (reply : PipeTempPost s l.tid vf writer result)
    (ret : p.Returns out) (elapsed : TimersExpired result.store out.store) :
    word out.values 4=word v 4 ∧ word out.values 53=word v 53 ∧
    DiagnosticKernel l out.store ∧ ReachableTimersQuiet {s with external:=out.store} l.tid ∧
    Memory.space out.store=Memory.space initial ∧ FileRep out.store stderr .stderr ∧
    ∀ a bits, a.toNat+bits/8≤0x419000 → NumDisjoint (a,bits/8) (stderr,Musl.Stdio.fileBytes) →
      NumDisjoint (a,bits/8) (0x4180ac,4) → memLoad out.store a bits=memLoad initial a bits := by
  have ctrl : word p.args 53=word v 53 := congrArg (Value.get 64) (regs.get 53 (by decide) (by decide))
  have wfs : word writer.args 53=0x418078 := (congrArg Prod.fst flush.ctrl).trans
    ((congrArg Prod.fst past.child.saved.2.2.2.2.2.2).trans (ctrl.trans fs))
  have wfile : WriteRequest.file writer=stderr := flush.file.trans room.stderr
  have push : KeptBytes mid.store writer.mem [(coreSlot vf,8)] := flush.memory ▸ KeptBytes.store ..
  have floor := prepared_.floor
  have upper := room.stack.high
  have w := (flush.sp ▸ room.stack.of_space push.space : Window writer.mem writer.rsp 112 8)
  have low := w.low
  have cs : writer.rsp.toNat=(coreSlot vf).toNat := congrArg BitVec.toNat flush.sp
  have outsidePush (a : Ptr) (n : Nat) (bound : a.toNat+n/8≤Memory.userLimit)
      (h : NumDisjoint (a,n/8) (coreSlot vf,8)) : memLoad writer.mem a n=memLoad mid.store a n := by
    apply push.load_disj room.stack.injective bound
    intro r hr; obtain rfl := List.mem_singleton.mp hr; exact ⟨upper,h⟩
  have err : Musl.errnoSlot (WriteRequest.prepared writer) (word writer.args 53)=0x4180ac := by
    unfold Musl.errnoSlot
    rw [wfs,w.loadOut (frame writer) (slotsIn writer rfl (by decide) (by decide) _)
      (show Outside writer.rsp 112 8 0x418078 (64/8) from ⟨by decide,.inl (by change 0x418078+8≤_; omega)⟩),
      outsidePush 0x418078 64 (by decide) (.inl (by change 0x418078+8≤(coreSlot vf).toNat; omega)),
      prepared_.reads _ _ (by decide) (.inr (by decide)),self]
    decide
  obtain ⟨W,initialEdits⟩ := prepared_.edits
  obtain ⟨ready,quiet⟩ := failedOpenReplyKernel ((kernel.kept initialEdits).kept push) reply
  refine ⟨?_,(congrArg Prod.fst ret.2.2.2.2.2.2.2.2).trans ctrl,ready.expired elapsed,
    expiredReachableTimers (s:={s with external:=result.store}) elapsed quiet,?_⟩
  · rw [ret.2.1,stack]; unfold Build.slot; bv_omega
  obtain ⟨prior,before,raw,k,resumed,wreg,written,id,_,_,post,rest⟩ := reply.flush
  have top : writer.rsp.toNat+8≤Memory.userLimit := cs ▸ upper
  have ceiling := openWriterCeiling room flush (err ▸ (by change 0x4180ac+4≤_; omega))
  have access := (room.writerInput flush).1
  have writes := post.keeps scratch
  have view := writes.1.trans push.space
  have file := WriteRequest.fileAccessOfSpace room.call.file view
  have undo := undoFrame vf file
  let clear := unbuffer vf written.store
  have sticky : KeptBytes clear (restored vf clear) [(stream vf,4)] := KeptBytes.store ..
  have after := sticky.space.trans (undo.space.trans view)
  have highRead {a : Ptr} {n : Nat} (bound : a.toNat+n/8≤Memory.userLimit) (high : (coreSlot vf).toNat+8≤a.toNat) :
      memLoad written.store a n=memLoad mid.store a n := by
    apply (writes.2 _ _ bound ?_).trans (outsidePush a n bound (.inr high))
    intro r hr
    have limit := ceiling _ hr
    exact w.injective.apart bound (Nat.le_trans limit top) (.inr (by dsimp only; omega))
  have old := (highRead (n:=64) room.call.old.1 prepared_.savedAbove.1).trans prepared_.buffer
  have outErr : memLoad clear (errSlot vf) 32=oldError vf vf.mem := by
    apply (undo.load prepared_.errorBound ?_).trans ((highRead prepared_.errorBound prepared_.savedAbove.2).trans prepared_.error)
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    apply (room.stack.injective.of_space view).apart prepared_.errorBound (room.stderr ▸ (by decide))
    rw [room.stderr]; have h := prepared_.savedAbove.2
    exact .inr (by change 0x417020+232≤(errSlot vf).toNat; omega)
  have coreApart : Apart mid.store (coreSlot vf) 8 (stream vf) Musl.Stdio.fileBytes := by
    rw [room.stderr]; exact room.stack.injective.apart upper (by decide) (.inr (by change 0x417020+232≤(coreSlot vf).toNat; omega))
  have apart := writerErrnoAway w.injective top (by omega) wfile err
  have permanent := flushRepAfterReset flush access.access writes.1 (post.beforeReset access scratch apart)
    room.call.file coreApart old outErr prepared_.projected
  rw [rest] at elapsed
  have timeSpace := congrArg (·.getD {}) elapsed.memory.1
  rw [←room.stderr]
  refine ⟨timeSpace.trans (after.trans initialEdits.space),
    permanent.ofFields timeSpace (fun _ _ _ => Musl.memLoad_of_memory elapsed.memory.1 elapsed.memory.2.1 _ _),?_⟩
  intro a bits bound streamOff errnoOff
  have limit := Nat.le_trans bound (by decide : 0x419000≤Memory.userLimit)
  have splus : (writer.rsp+8).toNat=writer.rsp.toNat+8 := by
    have user : Memory.userLimit<2^64 := by decide
    have h : writer.rsp.toNat+(8 : Ptr).toNat<2^64 := by change writer.rsp.toNat+8<2^64; omega
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt h]; rfl
  have start : ((writer.rsp+8)-2216).toNat=(writer.rsp+8).toNat-2216 := rsp_sub_toNat (k:=2216) (by change 2216≤(writer.rsp+8).toNat; omega)
  have keep := writerLoadsOutside post scratch w.injective (sp:=writer.rsp+8) (by omega) (by omega) (by omega)
    (by omega) wfile err a bits limit (by
      intro r hr; simp only [diagnosticWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl
      · exact .inl (by change a.toNat+bits/8≤((writer.rsp+8)-2216).toNat; omega)
      · exact room.stderr ▸ streamOff
      · exact errnoOff)
  have static : NumDisjoint (a,bits/8) (stream vf,Musl.Stdio.fileBytes) := streamOff
  have wordAt := (sticky.load limit (by
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    apply (room.stack.injective.of_space (undo.space.trans view)).apart limit (room.stderr ▸ (by decide))
    change a.toNat+bits/8≤(stream vf).toNat ∨ (stream vf).toNat+4≤a.toNat
    change a.toNat+bits/8≤(stream vf).toNat ∨ (stream vf).toNat+232≤a.toNat at static
    omega))
  apply (Musl.memLoad_of_memory elapsed.memory.1 elapsed.memory.2.1 a bits).trans
  apply wordAt.trans ((undo.load limit ?_).trans (keep.trans ((outsidePush a bits limit
    (.inl (by change a.toNat+bits/8≤(coreSlot vf).toNat; omega))).trans (prepared_.reads a bits bound (room.stderr ▸ streamOff)))))
  intro r hr; obtain rfl := List.mem_singleton.mp hr
  exact (room.stack.injective.of_space view).apart limit (room.stderr ▸ (by decide)) static

end ProvableZdr.Llama2c.BuildTokenizer.Machine
