import ProvableZdr.Gate.Proof.EngineProjection.PositionHistory
import ProvableZdr.Gate.Proof.EngineProjection.ResumePosition
import ProvableZdr.Gate.Proof.EngineProjection.PositionFootprint
import ProvableZdr.Gate.Proof.EngineProjection.DescriptorPosition
import ProvableZdr.Gate.Proof.EngineProjection.ExecPosition
import ProvableZdr.Gate.Proof.EngineProjection.ControlPosition
import ProvableZdr.Gate.Proof.EngineProjection.TransferPosition

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

/-- Preservation by the raw catalog rows that can edit descriptions and are
not covered by descriptor installation, seek or process exit. -/
def RawRows (numbers : List Nat) : Prop := ∀ {h s w tid answers r}, Invariant installed h s w →
    SourceFacts h s → ∀ (call : KernelData.PendingSyscall s.external tid),
    s.external.pendingSyscall? tid = some call → (Engine.syscallNumber call.entry.context).toNat ∈ numbers →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    Bounded s.external.openFiles → Bounded r.kernel.openFiles

/-- The four raw transfer handlers preserve the bound at every descriptor. -/
theorem rawTransfers : RawRows [0,1,19,20] := by
  intro h s w tid answers r _ src call _ member ran old key f ino row tag
  exact (IO.dispatch src.machine ⟨old⟩ call member ran).bounded row tag

private theorem belowEight {m : Nat} (small : ¬ 8 ≤ m) :
    m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by
  omega

/-- A descriptor of any task names, among files, only the tokenizer (5), the marker (6) or the
model (7): PID 1's slots and the children's tables pin every target. -/
private theorem seekTarget {h s} (src : SourceFacts h s) {tid t table n entry f inode}
    (task : s.external.task? tid = some t) (tableRow : s.external.fileTable? t.fileTable = some table)
    (listed : table.descriptors.get? n = some entry)
    (row : s.external.openFiles.openFiles.get? entry.openFileId = some f) (target : f.target = .file inode) :
    inode = 5 ∨ inode = 6 ∨ inode = 7 := by
  have df : LinuxUserPrelude.descriptorFile? s tid n = some f := by
    simp only [LinuxUserPrelude.descriptorFile?, Option.bind_eq_bind, task, Option.bind_some, tableRow, listed, row]
  by_cases one : tid = pid1
  · rw [one] at df
    obtain ⟨nsm,sock,model,p3,p4,p5,p6,p7,free⟩ := src.machine.fds.1
    have slot {m kind} (opt : Pid1OptionalDescriptor s m kind) (same : m = n) : kind f.target := by
      subst same
      rcases opt with none | ⟨g,dg,kd⟩
      · rw [df] at none; cases none
      · rw [df] at dg; cases dg; exact kd
    by_cases big : 8 ≤ n
    · rw [free n big] at df; cases df
    -- `DescriptorNumber` and inode ids are `Nat` abbreviations that `omega` does not read, so the
    -- slot number is split over `Nat` and each target equation is taken apart by constructor
    rcases belowEight big with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases slot nsm rfl with ht | ht <;> (have e := target.symm.trans ht; cases e) <;> decide
    · obtain ⟨_, ht⟩ := slot sock rfl; have e := target.symm.trans ht; cases e
    · rcases slot model rfl with ht | ⟨_, ht⟩ <;> (have e := target.symm.trans ht; cases e) <;> decide
    · obtain ⟨_, ht⟩ := slot p3 rfl; have e := target.symm.trans ht; cases e
    · obtain ⟨_, ht⟩ := slot p4 rfl; have e := target.symm.trans ht; cases e
    · obtain ⟨_, ht⟩ := slot p5 rfl; have e := target.symm.trans ht; cases e
    · obtain ⟨_, ht⟩ := slot p6 rfl; have e := target.symm.trans ht; cases e
    · obtain ⟨_, ht⟩ := slot p7 rfl; have e := target.symm.trans ht; cases e
  · by_cases exe : childExecutable s tid = some 4
    · rcases src.machine.childFds.engine tid n f one exe df with
        (⟨_, _, _, ht⟩ | ⟨_, _, _, ht⟩) | ⟨_, ht | ht, _⟩ <;>
        (have e := target.symm.trans ht; cases e) <;> decide
    · have k := src.machine.childFds.gate tid t table n entry f one task exe tableRow listed row
      cases close : entry.closeOnExec
      · have k := k.1 close
        simp [target, ChildStdio] at k
      · rcases k.2 close with ⟨_, ht | ⟨_, ht⟩⟩ | ⟨_, _, ht⟩ | ⟨_, _, _, ht⟩ | ⟨_, _, ⟨_, ht⟩, _⟩ <;>
          (have e := target.symm.trans ht; cases e) <;> decide

/-- The marker (inode 6) keeps its boot contents along every accepted history (the file contract
lets only inode 7 change), so its size is the boot marker's. -/
private theorem markerSize {h s w} (inv : Invariant installed h s w) {size pages}
    (found : s.external.fileSystem.contents.get? 6 = some (.known size pages)) :
    size ≤ LinuxUser.Syscalls.Files.maxFileOffset := by
  have hist {g t} (r : Reached installed g t) (files : ∀ e ∈ g, OnlyModelFile e) :
      ∀ {size pages}, t.external.fileSystem.contents.get? 6 = some (.known size pages) →
        size ≤ LinuxUser.Syscalls.Files.maxFileOffset := by
    induction r with
    | @boot b _ _ loaded =>
      intro size pages found
      rw [(Files.boot_files loaded).1] at found
      have boot : ∃ n qs, (bootRoot gateElf b.minor).tree.contents.get? 6 = some (.known n qs) ∧
          n ≤ LinuxUser.Syscalls.Files.maxFileOffset := ⟨_, _, rfl, by first | decide | decide +kernel⟩
      obtain ⟨n, qs, row, small⟩ := boot
      cases Option.some.inj (row.symm.trans found)
      exact small
    | @snoc pre before d after es prior step ih =>
      intro size pages found
      obtain ⟨_,_,_,_,_,_,contents,_⟩ := files ⟨before,d,after,es⟩ (by simp)
      exact ih (fun e mem => files e (List.mem_append_left _ mem)) ((contents 6 (by decide)).trans found)
  exact hist inv.reached (fun e mem => (inv.edges e mem).files) found

/-- The files a calling task's descriptors name carry the tmpfs ceiling `MAX_LFS_FILESIZE` and
sizes within it: the model by the machine invariant and its checkpoint storage bound, the tokenizer
and the marker by their boot rows. -/
private theorem seekLimits {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    SeekLimits s.external := by
  intro table n entry f inode cur listed row target
  have ceiling (bound : ∀ md, s.external.fileSystem.metadata.get? inode = some md →
      md.maxBytes = .known (.exact (2^63-1))) :
      ∀ {md b}, s.external.fileSystem.metadata.get? inode = some md → md.kind = .regular →
        md.maxBytes.toOption = some b → MaxBytesBounds.high b ≤ LinuxUser.Syscalls.Files.maxFileOffset := by
    intro md b stored _ known
    rw [bound md stored] at known
    cases known
    first | exact Nat.le_refl _ | decide
  cases cu : s.external.current with
  | none => simp [KernelData.currentFileTable?, KernelData.currentTask?, cu] at cur
  | some tid =>
    cases tk : s.external.task? tid with
    | none => simp [KernelData.currentFileTable?, KernelData.currentTask?, cu, tk] at cur
    | some t =>
      have tableRow : s.external.fileTable? t.fileTable = some table := by
        simpa [KernelData.currentFileTable?, KernelData.currentTask?, cu, tk] using cur
      rcases seekTarget src tk tableRow listed row target with rfl | rfl | rfl
      · obtain ⟨tok, pages, data, _, _⟩ := Files.exec_tokenizer inv.reached (fun e mem => (inv.edges e mem).files)
        refine ⟨ceiling (fun md stored => ?_), fun found => ?_⟩
        · cases Option.some.inj (tok.symm.trans stored)
          rfl
        · cases Option.some.inj (data.symm.trans found)
          exact Nat.le_trans (Nat.le_add_right _ _) ProvableZdr.Llama2c.BuildTokenizer.File.frozenOffsetBound
      · refine ⟨ceiling (fun md stored => ?_), markerSize inv⟩
        cases Option.some.inj ((Extra.KernelStop.ReplyCases.markerReadFile inv).1.symm.trans stored)
        rfl
      · refine ⟨ceiling (fun md stored => (src.machine.file7.metadata md stored).maximum), fun found => ?_⟩
        exact Nat.le_trans
          ((ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.weights_storage inv src).contents _ _ found).1
          (by first | decide | decide +kernel)

theorem atSource (raw : RawRows [0,1,19,20]) {h s w}
    (inv : Invariant installed h s w) : Bounded s.external.openFiles := by
  intro key f ino row tag
  refine atSourceOf (reply := ?reply) (resume := ?resume) inv row tag
  case resume =>
    intro h s w u es who answers prior src step old key f ino row tag
    exact resume src.machine step old row tag
  case reply =>
    intro h s w u es answers prior src step old key f ino row tag
    have mi := src.machine
    have state : ReleaseState s.external := ⟨old,mi.pid1.noKvm,mi.sockets⟩
    cases KernelFrame.reply mi step with
    | @start tid t ctx addr r cur found phase ran done_ stores noStore started tasks groups stored timers rows =>
      rw [rows.opened] at row
      exact old row tag
    | @exit tid t work r cur found phase ran done_ stage release notify stored timers outcome after =>
      rw [(Quiet.stored_tables stored).2] at row
      exact (exitAdvance state ran).bounded row tag
    | @syscall tid call r pend ran done_ allowed kept ready noRestore init common forkRows
        openRows ordinary devices metadata writer stored timers exec group after =>
      let nr := Engine.syscallNumber call.entry.context
      by_cases quiet : (Quiet.footprint nr.toNat).openFiles = false
      · exact keptReply prior src step call pend quiet old row tag
      rw [(Quiet.stored_tables stored).2] at row
      by_cases rest : nr.toNat ∈ [0,1,19,20]
      · exact raw prior src call pend rest ran old row tag
      have others : nr.toNat ∈ [2,3,8,9,16,33,41,42,59,62,231,293] := by
        have partition : ∀ n ∈ childReplyNumbers, (Quiet.footprint n).openFiles = false ∨
            n ∈ [0,1,19,20] ∨ n ∈ [2,3,8,9,16,33,41,42,59,62,231,293] := by decide
        exact ((partition nr.toNat allowed).resolve_left quiet).resolve_left rest
      change Syscalls.execute s.external nr _ _ _ = .ok r at ran
      simp only [List.mem_cons,List.not_mem_nil,or_false] at others
      rcases others with n | n | n | n | n | n | n | n | n | n | n | n
      · rw [show nr = 2 from BitVec.eq_of_toNat_eq n] at ran
        exact openFile mi old ran row tag
      · rw [show nr = 3 from BitVec.eq_of_toNat_eq n] at ran
        exact (close state ran).bounded row tag
      · rw [show nr = 8 from BitVec.eq_of_toNat_eq n] at ran
        exact seek old (seekLimits prior src) mi.pid1.noKvm ran row tag
      · rw [show nr = 9 from BitVec.eq_of_toNat_eq n] at ran
        exact (mmap state ran).bounded row tag
      · have num : nr = 16 := BitVec.eq_of_toNat_eq n
        rw [num] at ran
        rw [ioctl mi call num ran] at row
        exact old row tag
      · rw [show nr = 33 from BitVec.eq_of_toNat_eq n] at ran
        exact (dup2 state ran).bounded row tag
      · rw [show nr = 41 from BitVec.eq_of_toNat_eq n] at ran
        exact socket mi old ran row tag
      · have num : nr = 42 := BitVec.eq_of_toNat_eq n
        rw [num] at ran
        rw [connect prior src call pend num ran] at row
        exact old row tag
      · rw [show nr = 59 from BitVec.eq_of_toNat_eq n] at ran
        exact (FilePosition.exec mi call state ran).bounded row tag
      · have num : nr = 62 := BitVec.eq_of_toNat_eq n
        rw [num] at ran
        exact (kill prior src call num state ran).bounded row tag
      · rw [show nr = 231 from BitVec.eq_of_toNat_eq n] at ran
        exact (exitGroup state ran).bounded row tag
      · rw [show nr = 293 from BitVec.eq_of_toNat_eq n] at ran
        exact pipe2 mi call old ran row tag

end ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
