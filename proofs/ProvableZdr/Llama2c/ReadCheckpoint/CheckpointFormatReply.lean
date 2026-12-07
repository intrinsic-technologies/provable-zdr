import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatAdmission
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatFooter
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatterExit
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempRep
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Stream

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio PipeWrite WriteRequest Vfprintf Llama2c.Calls Composition Llama2c.Main.Exit ProvableZdr.Llama2c.RunState.Machine
set_option maxRecDepth 10000

private theorem checkpointErrnoApart {v m h} {p : @CheckpointWritePacket v m h} {l} (ad : CheckpointWriteAdmission p l)
    {a : Ptr} {n : Nat} (small : a.toNat+n≤0x419000) (off : NumDisjoint (a,n) (0x4180ac,4)) :
    ∀ r ∈ errnoRanges p.writer, Apart p.writer.mem a n r.1 r.2 := by
  intro r hr
  rcases StateConstructor.errnoRange hr with ⟨k,member,rfl⟩|rfl
  · have hk : k≤144 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at member; omega
    exact ad.window.outApart ⟨Nat.le_trans small (by decide),.inl (Nat.le_trans small ad.floor)⟩
      ⟨k,by omega,by change 8≤k+8; omega,rfl⟩
  · change Apart _ a n (Musl.errnoSlot (prepared p.writer) (word p.writer.args 53)) 4
    rw [ad.errno]; exact ad.window.injective.apart (Nat.le_trans small (by decide)) (by decide) off

/-- A pipe reply restores the permanent stderr FILE, the two call frames,
    the empty exit FILE table and the TLS self pointer. -/
theorem checkpointFormatReturnRoom {l : Launch} {v s h} (p : @CheckpointWritePacket v s.external h)
    (saved : CheckpointSaved p) (ad : CheckpointWriteAdmission p l)
    (common : DiagnosticCommon v s.external) (data : DiagnosticMessage l v s 22)
    {before raw k m regs o} (post : PipeWrite.Post p.writer 2 l.ports.sink l.tid before raw k m regs o) :
    CheckpointFormatReturnRoom h.caller h.vf o.store := by
  have push : KeptBytes p.mid.store p.writer.mem [(coreSlot h.vf,8)] := p.flush.memory ▸ KeptBytes.store ..
  have writes := post.keeps ad.scratch
  have view := writes.1.trans push.space
  have file := WriteRequest.fileAccessOfSpace p.room.call.file view
  have undo := undoFrame h.vf file
  let clear := unbuffer h.vf o.store
  have sticky : KeptBytes clear (restored h.vf clear) [(stream h.vf,4)] := KeptBytes.store ..
  have after := sticky.space.trans (undo.space.trans view)
  have win := h.window
  have floor := h.floor
  have w := ad.window
  have low := ad.floor
  have high := w.high
  have sc : coreSlot h.vf=h.vf.rsp-416 := by unfold coreSlot Vfprintf.base; bv_omega
  have sb : oldBuffer h.vf=h.vf.rsp-384 := by unfold oldBuffer Vfprintf.base; bv_omega
  have se : errSlot h.vf=h.vf.rsp-396 := by unfold errSlot Vfprintf.base; bv_omega
  have wn : p.writer.rsp.toNat=h.vf.rsp.toNat-416 := (p.flush.sp.trans sc) ▸ win.at_ (k:=416) (by decide)
  have on_ : (oldBuffer h.vf).toNat=h.vf.rsp.toNat-384 := sb ▸ win.at_ (k:=384) (by decide)
  have en : (errSlot h.vf).toNat=h.vf.rsp.toNat-396 := se ▸ win.at_ (k:=396) (by decide)
  have ep : (Musl.errnoSlot (prepared p.writer) (word p.writer.args 53)).toNat+4≤p.writer.rsp.toNat :=
    ad.errno ▸ (by change 0x4180ac+4≤_; omega)
  have ceiling := checkpointWriterCeiling p.room p.flush ep
  have outsidePush (a : Ptr) (bits : Nat) (bound : a.toNat+bits/8≤Memory.userLimit)
      (gap : NumDisjoint (a,bits/8) (p.writer.rsp,8)) : memLoad p.writer.mem a bits=memLoad p.mid.store a bits := by
    apply push.load_disj p.room.stack.injective bound
    intro r hr; obtain rfl := List.mem_singleton.mp hr; exact ⟨p.room.stack.high,p.flush.sp ▸ gap⟩
  have highRead {a : Ptr} {bits : Nat} (bound : a.toNat+bits/8≤Memory.userLimit) (above : p.writer.rsp.toNat+8≤a.toNat) :
      memLoad o.store a bits=memLoad p.mid.store a bits := by
    apply (writes.2 _ _ bound ?_).trans (outsidePush _ _ bound (.inr above))
    intro r hr; have end_ := ceiling _ hr
    exact w.injective.apart bound (Nat.le_trans end_ high) (.inr (Nat.le_trans end_ above))
  have wl := win.low
  have limit := win.high
  have errLow : (errSlot h.vf).toNat+4≤Memory.userLimit := by omega
  have old := (highRead p.room.call.old.1 (by omega)).trans saved.buffer
  have keepErr : memLoad clear (errSlot h.vf) 32=oldError h.vf h.vf.mem := by
    apply (undo.load errLow ?_).trans ((highRead errLow (by omega)).trans saved.error)
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    rw [p.room.stderr]; exact (p.room.stack.injective.of_space view).apart errLow (by decide)
      (.inr (by change 0x417020+232≤(errSlot h.vf).toNat; omega))
  have slotApart : Apart p.mid.store (coreSlot h.vf) 8 (stream h.vf) Musl.Stdio.fileBytes := by
    rw [p.room.stderr]; apply p.room.stack.injective.apart p.room.stack.high (by decide)
    exact .inr (by change 0x417020+232≤(coreSlot h.vf).toNat; rw [←p.flush.sp]; omega)
  have fp : WriteRequest.file p.writer = stderr := p.flush.file.trans p.room.stderr
  have permanent := flushRepAfterReset p.flush p.input.access writes.1
    (post.beforeReset p.input ad.scratch (by rw [fp]; exact checkpointErrnoApart ad (by decide) (.inl (by decide))))
    p.room.call.file slotApart old keepErr saved.projected
  rw [p.room.stderr] at permanent
  obtain ⟨_,initial⟩ := saved.edits
  have finalView := after.trans initial.space
  have info : MessageStore (⟨v,s.external⟩ : Call) (restored h.vf clear) := by
    refine ⟨finalView,?_,permanent,?_⟩
    · intro a bits small off err
      have cap := Nat.le_trans small (by decide : 0x419000≤Memory.userLimit)
      have gap : NumDisjoint (a,bits/8) (stream h.vf,Musl.Stdio.fileBytes) := p.room.stderr ▸ off
      apply (sticky.load cap ?_).trans ((undo.load cap ?_).trans ((writes.2 _ _ cap ?_).trans
        ((outsidePush _ _ cap (.inl (by change a.toNat+bits/8≤p.writer.rsp.toNat; omega))).trans (saved.loads a bits small off))))
      · intro r hr; obtain rfl := List.mem_singleton.mp hr
        apply (p.room.stack.injective.of_space (undo.space.trans view)).apart cap (p.room.stderr ▸ (by decide))
        change a.toNat+bits/8≤(stream h.vf).toNat ∨ (stream h.vf).toNat+4≤a.toNat
        change a.toNat+bits/8≤(stream h.vf).toNat ∨ (stream h.vf).toNat+232≤a.toNat at gap; omega
      · intro r hr; obtain rfl := List.mem_singleton.mp hr; exact (p.room.stack.injective.of_space view).apart cap (p.room.stderr ▸ (by decide)) gap
      · intro r member; rcases List.mem_append.mp member with saved_|file_
        · rcases List.mem_append.mp saved_ with spills|errno
          · exact w.outApart ⟨cap,.inl (Nat.le_trans small ad.floor)⟩ (slotsIn p.writer rfl (by decide) (by decide) _ r spills)
          · exact checkpointErrnoApart ad small err r errno
        · obtain rfl := List.mem_singleton.mp file_; rw [fp]; exact w.injective.apart cap (by decide) off
    · unfold pending
      change (field (restored h.vf (unbuffer h.vf o.store)) stderr 40 64).toNat -
        (field (restored h.vf (unbuffer h.vf o.store)) stderr 56 64).toNat = 0
      rw [(stderrBounds permanent).1]; exact Nat.sub_self _
  have feet := checkpointMessageFooter p.room p.flush h.arrived (saved.window.shrink (by decide) (by decide))
    saved.footer saved.guard saved.write ad.scratch ep post
  have initialPush : KeptBytes s.external h.caller.mem [(slot v,8)] := h.callerMem ▸ KeptBytes.store ..
  exact ⟨feet.1.1,feet.1.2.1,feet.1.2.2,finalView.trans initialPush.space.symm,feet.2.2.1,
    (info.load 0x418078 64 (by decide) (.inr (by decide)) (.inl (by decide))).trans common.tls.2,
    checkpointReturnedTable info data.table⟩

end ProvableZdr.Llama2c.ReadCheckpoint
