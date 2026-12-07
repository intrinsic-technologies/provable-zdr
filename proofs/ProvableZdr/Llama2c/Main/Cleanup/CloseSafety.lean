import ProvableZdr.Llama2c.Main.Cleanup.ClosePipes

namespace ProvableZdr.Llama2c.Main.Cleanup.Close
open X86 LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition

private def selected (m : KernelData) (fd : Nat) := do
  let table ← m.currentFileTable?
  return (← table.descriptors.get? fd).openFileId

private theorem selectedAt {s : KernelState} {tid} (cur : s.external.current=some tid) (fd) :
    descriptionId? s tid fd=selected s.external fd := by
  simp only [descriptionId?,selected,KernelData.currentFileTable?,KernelData.currentTask?,cur,Option.bind_some]
  cases s.external.task? tid <;> rfl

private theorem descriptor (s : KernelState) (tid fd) : descriptorFile? s tid fd=
    (descriptionId? s tid fd).bind s.external.openFiles.openFiles.get? := by
  unfold descriptorFile? descriptionId?
  cases s.external.task? tid with
  | none => rfl
  | some t =>
    simp only [Option.bind_some,Option.bind_eq_bind]
    cases s.external.fileTable? t.fileTable with
    | none => rfl
    | some tab =>
      simp only [Option.bind_some,Option.bind_eq_bind]
      cases tab.descriptors.get? fd <;> rfl

private theorem afterId {s : KernelState} {tid k args inode fd} (cur : s.external.current=some tid)
    (regular : Musl.Stdio.DescriptorIs s.external (args.arg1.setWidth 32).toNat (.file inode))
    (nk : NoKvm s.external) (out : CloseOutcome s.external args 0 k) :
    descriptionId? {s with external:=k} tid fd=
      if (args.arg1.setWidth 32).toNat=fd then none else descriptionId? s tid fd := by
  rw [selectedAt ((out.kept nk).1.trans cur),selectedAt cur]
  simp only [selected,Musl.Stdio.Close.erased (Musl.Stdio.Close.readyOfFile regular nk) out]
  cases s.external.currentFileTable? with
  | none => split <;> rfl
  | some table =>
    simp only [Option.map_some,Option.bind_some]
    change (((table.descriptors.erase _).get? fd).bind (fun e => some e.openFileId))=_
    simp only [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase,Std.compare_eq_iff_eq]
    split <;> rfl

/-- Closing the model's regular descriptor erases fd 3. Both pipe queues
    and the external sink reader keep their actual values. -/
theorem rawSafePipe {l : Launch} {s : KernelState} {dst args} (cur : s.external.current=some l.tid)
    (src : Safe l.initial s l.tid l.ports) (frame : PipeFrame l s)
    (fd3 : (args.arg1.setWidth 32).toNat=3) (nk : NoKvm s.external)
    (regular : Musl.Stdio.DescriptorIs s.external (args.arg1.setWidth 32).toNat (.file l.ports.model))
    (out : CloseOutcome s.external args 0 dst) :
    Safe l.initial {s with external:=dst} l.tid l.ports ∧ PipeFrame l {s with external:=dst} := by
  let z := {s with external:=dst}
  have view := descriptions nk regular out
  have idAt (fd : Nat) : descriptionId? z l.tid fd=if 3=fd then none else descriptionId? s l.tid fd :=
    fd3 ▸ afterId cur regular nk out
  have stdio {fd p mode} (other : (3 : Nat)≠fd) (old : descriptorFile? s l.tid fd=some (pipeFile p mode)) :
      descriptorFile? z l.tid fd=some (pipeFile p mode) ∧ dst.pipe? p=s.external.pipe? p := by
    rw [descriptor] at old ⊢
    obtain ⟨id,chosen,found⟩ := Option.bind_eq_some_iff.mp old
    rw [idAt,ite_eq_right other,chosen,Option.bind_some]
    exact ⟨view.pipe id _ _ found rfl,view.queue id _ _ found rfl⟩
  obtain ⟨stdin_,source⟩ := stdio (by decide) frame.stdin
  obtain ⟨stdout_,sink⟩ := stdio (by decide) frame.stdout
  have stderr_ := (stdio (by decide) frame.stderr).1
  have streams : PipeFrame l z :=
    ⟨stdin_,stdout_,stderr_,fun fd h => by
       have separate : (3 : Nat)≠fd := by rcases (show fd=0 ∨ fd=1 ∨ fd=2 from by simpa using h) with rfl|rfl|rfl <;> decide
       rw [idAt,ite_eq_right separate]; exact frame.identities fd h,
     source ▸ frame.source,(view.writer _).trans frame.closed,sink ▸ frame.sink,(view.reader _).trans frame.reader⟩
  obtain ⟨_,tasks,spaces,backing⟩ := out.kept nk
  obtain ⟨_,files,ttys⟩ := close_outcome_resources nk out
  have task (t : Tid) : dst.task? t=s.external.task? t := by unfold KernelData.task?; rw [tasks]
  have space (p : AddressSpaceId) : dst.space? p=s.external.space? p := by unfold KernelData.space?; rw [spaces]
  refine ⟨⟨fun t u present => src.completions t u (task t ▸ present),⟨files.trans src.files.1,
    fun p hp off hi => by change dst.backing.read p off=_; rw [backing]; exact src.files.2 p hp off hi⟩,?_,?_,?_,?_⟩,streams⟩
  · intro fd opened hit
    change descriptorFile? z l.tid fd=some opened at hit
    rw [descriptor,idAt] at hit
    split at hit
    · contradiction
    · obtain ⟨id,chosen,found⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨old,orig,stable⟩ := view.before id opened found
      have before : descriptorFile? s l.tid fd=some old := by rw [descriptor,chosen]; exact orig
      have allowed := src.opened fd old before
      have same : opened=old := stable (by
        rcases allowed with ⟨_,t⟩|⟨_,t⟩|⟨t|t,_⟩
        · exact .inl ⟨_,t⟩
        · exact .inl ⟨_,t⟩
        · exact .inr ⟨_,t⟩
        · exact .inr ⟨_,t⟩)
      exact same ▸ allowed
  · intro u q hu hq
    exact src.mapped u q (task _ ▸ hu) (space _ ▸ hq)
  · intro t
    simpa only [ttyWritten,KernelData.tty?,ttys] using src.ttys t
  · simpa only [pipeBytes,sink] using src.bounded

end ProvableZdr.Llama2c.Main.Cleanup.Close
