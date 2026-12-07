import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointItem
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderModeWrites
import ProvableZdr.Llama2c.Musl.Stdio.FreadRegularInv

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- All writes admitted by the actual mode and regular-data callbacks keep
the static streams, list links and global words of the singleton checkpoint. -/
theorem CheckpointItem.persistent {c above initial id pages body pos} (it : CheckpointItem c above initial id pages body pos)
    (errno : Musl.errnoSlotOf c.args c.mem=0x4180ac) : Fread.Persistent c [⟨Fread.fp c,.checkpoint⟩] := by
  have h := it.room
  have errOff : NumDisjoint (0x4180ac,4) (Fread.fp c,allocationBytes) := by
    have e := it.state.errnoFile
    change NumDisjoint (Musl.errnoSlotOf c.args c.mem,4) _ at e; rwa [errno] at e
  refine ⟨h.retained it.below it.statics,h.modeRoom rfl,regularWrites h.window h.allocated.1 h.offStack it.below it.statics errOff h.modeParts,?_⟩
  intro n m log past o mode v regs a child ready
  obtain ⟨bound,atMode⟩ := it.state.history h it.whole it.ready.entry it.below it.statics past
  have live := atMode.oriented h mode child
  have lt : n.toNat<(Fread.size c).toNat := by
    apply Nat.lt_of_le_of_ne bound
    intro eq
    apply ready.input.positive
    rw [child.count,BitVec.eq_of_toNat_eq eq.symm,BitVec.sub_self]; rfl
  have fs := callbackFS regs child
  have buf : a.buf=checkpointBuf c := by
    have b := ready.input.buffer; rw [child.file,live.file.buf] at b; exact b.symm
  have room := h.callbackAccess child live.view lt it.whole (fs ▸ live.tls)
    (fs ▸ live.tpFile) (fs ▸ live.tpErrno) (fs ▸ live.errnoFile)
  have err := (callbackPreparedTls (buf:=checkpointBuf c) child (h.window.of_space live.view) (fs ▸ live.tls)).2
  rw [fs,live.errnoEntry,errno] at err
  constructor
  · intro x hx
    have a := room.2 x (buf ▸ hx)
    rw [child.file] at a
    exact Apart.of_space' live.view.symm a
  · apply regularWrites h.window h.allocated.1 h.offStack it.below it.statics errOff
    intro x hx
    rcases callbackFootprintWithLinks h child lt x (buf ▸ hx) with stack|dest|file|rfl
    · left; unfold Within; dsimp only; rw [h.window.base]
      have low := h.window.low; omega
    · left; unfold Within; dsimp only; rw [h.window.base]
      have low := h.window.low; have lo := h.destLow; have hi := h.destHigh; omega
    · exact .inr (.inl file)
    · right; right; rw [fs,err]

theorem CheckpointItem.stdioAfter {c above initial id pages body pos s H phase o rs}
    (it : CheckpointItem c above initial id pages body pos)
    (inv : StdioInv s (FileHeap.owns H) [⟨Fread.fp c,.checkpoint⟩] phase c.mem)
    (errno : Musl.errnoSlotOf c.args c.mem=0x4180ac) (post : Fread.regularSpec.post c o rs) :
    StdioInv s (FileHeap.owns H) [⟨Fread.fp c,.checkpoint⟩] phase o.store :=
  post.2.1.preserve it.ready.entry (it.persistent errno) inv

end ProvableZdr.Llama2c.ReadCheckpoint
