import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointItem
import ProvableZdr.Llama2c.Musl.Stdio.ExitFileWindows

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Calls Mallocng ReadRequest

/-- A zero-byte regular-file callback can update flags and errno. Its
    caller's equal read pointers survive the callback. -/
theorem readZeroConsumed {a : ReadFile.Activation} {o rs} (post : ReadFile.Post a o rs) (r : ReadFile.Ready a)
    (empty : ExitFile.consumed a.caller.mem (word a.caller.args 7)) (zero : word o.values 0=0)
    (extra : ReadFile.ScratchApart a.caller a.buf) : ExitFile.consumed o.store (word a.caller.args 7) := by
  let c := a.caller
  let fp := word c.args 7
  obtain ⟨_,_,before,_,tid,raw,out,m,v,file,_,cur,inc,_,_,_,_,data,back,actual⟩ := post
  have across := ReadFile.Across.of_data inc cur data back
  have nonpos : ¬0<raw.toInt := by
    cases data with
    | error err => cases err <;> decide
    | copied n mid req _ _ _ _ _ =>
      by_cases z : n=0
      · subst n; decide
      · have count := ReadFile.positiveCount actual rfl (Nat.pos_of_ne_zero z) req a.source.small r.input.positive
        have positive : 0<(word a.caller.args 2).toNat := by have := r.input.positive; bv_omega
        rw [zero] at count; change 0=_ at count; omega
  obtain ⟨ax,sp,fs,actions⟩ := actual
  rw [ite_eq_right nonpos] at actions
  have written := actions.2.2.1
  have keep (off : Nat) (nz : 4≤off) (limit : off+8≤232) :
      field o.store fp off 64=field c.mem fp off 64 := by
    apply Eq.trans _ (across.field r.layout r.input off 64 limit (by decide))
    apply written.load (r.input.file.readAt off 8 limit (by decide)).1
    intro w hw
    apply Apart.of_space' across.space
    rcases List.mem_append.mp hw with scratch|flag
    · have piece := r.scratch.activeSubset across sp fs w scratch
      exact (r.input.file.apartFrame (extra w piece) off 8 limit (by decide)).symm
    · obtain rfl := List.mem_singleton.mp flag
      simpa using
        r.input.file.apartAt off 8 0 4 limit (by decide) (by decide) (by decide) (.inr nz)
  exact (keep 8 (by decide) (by decide)).trans (empty.trans (keep 16 (by decide) (by decide)).symm)

/-- Both short fread paths (sticky EOF and a zero callback) leave the
    checkpoint FILE consumed. The drained exit hook therefore needs no seek. -/
theorem CheckpointItem.shortConsumed {c above initial inode pages body pos o rs}
    (it : CheckpointItem c above initial inode pages body pos) (post : Fread.regularSpec.post c o rs)
    (short : word o.values 0≠1) : ExitFile.consumed o.store (Fread.fp c) := by
  have past {n m log} (h : Fread.History c n m log) := (it.state.history it.room it.whole it.ready.entry it.below it.statics h).2
  cases post.2.1 with
  | full _ count => exact (short count).elim
  | sticky hist _ end_ _ =>
    obtain ⟨_,orient,_,store⟩ := end_
    have fields := orient.stream (it.room.modeRoom (past hist).view) (past hist).file
    rw [store]; exact fields.2.2.1.trans fields.2.2.2.symm
  | @stopped n m prior a result log hist less step zero store count =>
    obtain ⟨mid,orient,_,regs,child⟩ := step.oriented
    have here := past hist
    have live := here.oriented it.room orient child
    have mode := it.room.modeRoom here.view
    have cursors := orient.stream mode here.file
    have link := child.memory ▸ KeptBytes.store mid.store (Fread.childSlot c) Fread.dataPC
    have apart := Apart.of_space' orient.frame.space mode.linkFile
    have access := fileAccessOf cursors.1 (it.room.window.injective.of_space (orient.frame.space.trans here.view))
    have keep (off : Nat) (bound : off+8≤232) :
        field a.caller.mem (Fread.fp c) off 64=field mid.store (Fread.fp c) off 64 := by
      apply link.load (access.readAt off 8 bound (by decide)).1
      intro r member; obtain rfl := List.mem_singleton.mp member
      exact (access.apartFrame apart off 8 bound (by decide)).symm
    have eq := callbackFS regs child
    have buf := step.ready.input.buffer
    rw [child.file,live.file.buf] at buf
    have extra := (it.room.callbackAccess child live.view less it.whole (eq ▸ live.tls) (eq ▸ live.tpFile)
      (eq ▸ live.tpErrno) (eq ▸ live.errnoFile)).2
    rw [store,←child.file]
    exact readZeroConsumed step.result step.ready (child.file ▸ (keep 8 (by decide)).trans
      (cursors.2.2.1.trans (cursors.2.2.2.symm.trans (keep 16 (by decide)).symm))) zero (buf ▸ extra)

end ProvableZdr.Llama2c.ReadCheckpoint
