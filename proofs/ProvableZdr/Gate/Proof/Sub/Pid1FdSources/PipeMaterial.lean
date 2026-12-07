import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSequence
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PrepClose

/-! # The two surviving launch pipes and their BSS words -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open CallSetup Census Sub.Kept Sub.Pid1OpenSites PipeSlots

private def EndAt (L : Ledger) (fd : Nat) (id : PipeId) (mode : BitVec 32) : Prop :=
  ∃ f, L fd = some f ∧ f.target = .pipe id ∧ f.status = mode

private structure InputMaterial (h : List Edge) (s : KernelState) : Prop where
  readWord : WordAt s 0x451080 2
  writeWord : WordAt s 0x451084 3
  «ends» : ∃ id, EndAt (pid1FdLedger h) 2 id 0 ∧ EndAt (pid1FdLedger h) 3 id 1

private theorem input_of_pair {g t h s} (ret : PipeReturn .first g t)
    (pair : Pid1Prov.ForkPairReply ret.before ret.after_ 0x451080 2 3)
    (ledger : pid1FdLedger h = pid1FdLedger g)
    (bytes : ∀ a, BssFdAddress a → Control.gateByte s a = Control.gateByte t a) :
    InputMaterial h s := by
  obtain ⟨read,write⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ForkAllocation ProvableZdr.Gate.Proof.Pid1Prov.pairWords) pair.words
  have move {addr fd} (tag : ∀ j < 4, BssFdAddress (addr+j)) (word : WordAt ret.after_ addr fd) :
      WordAt s addr fd := wordAt_of_eq tag (fun a m => (bytes a m).trans (ret.words a m)) word
  have rd := (ret.ledgerFile 2).trans (pair.files 2)
  have wr := (ret.ledgerFile 3).trans (pair.files 3)
  exact ⟨move (fd_pipes (by decide) (by decide)) read,move (fd_pipes (by decide) (by decide)) write,
    ret.before.external.freshPipe,⟨_,ledger ▸ rd,rfl,rfl⟩,⟨_,ledger ▸ wr,rfl,rfl⟩⟩

private theorem output_of_pair (agree : SourceAgreement) {h s} (ret : PipeReturn .second h s)
    (old : InputMaterial ret.history ret.before) (pair : Pid1Prov.ForkPairReply ret.before ret.after_ 0x451088 4 5) :
    ForkMaterial h s ∧ WordAt s 0x451084 3 := by
  obtain ⟨input,⟨reader,rd,rT,rS⟩,⟨writer,wr,wT,_⟩⟩ := old.ends
  obtain ⟨id,fd,_,pipe⟩ := ret.ownership
  have byte := pipe.fd0Bytes 0 (by decide)
  have three : Control.gateByte ret.before 0x451084 = some (UInt8.ofNat 3) := old.writeWord 0 (by decide)
  have same : UInt8.ofNat fd = 3 := Option.some.inj (byte.symm.trans three)
  have small := pipe.fd0Lt
  have fdEq : fd = 3 := by
    have eq := congrArg UInt8.toNat same
    change fd % 256 = 3 at eq
    omega
  obtain ⟨wfile,atFd,atPipe,_⟩ := pipe.wrExist
  rw [fdEq] at atFd
  obtain ⟨g,found,_,kept⟩ := (agree ret.prior ret.source).held 3 writer wr
  obtain rfl := Option.some.inj (found.symm.trans atFd)
  have tt := kept.eq ⟨by rw [wT]; nofun,by rw [wT]; nofun,by rw [wT]; nofun⟩
  have eq := OpenTarget.pipe.inj (atPipe.symm.trans (tt.trans wT))
  have different : input ≠ ret.before.external.freshPipe := eq ▸ Ne.symm
    ((privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.freshPipe_ne) pipe.pipeEmpty)
  obtain ⟨_,output⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ForkAllocation ProvableZdr.Gate.Proof.Pid1Prov.pairWords) pair.words
  obtain ⟨reader',held,rt,rs⟩ := ret.keepEnd_of_agreement agree rd rT
  have new := (ret.ledgerFile 5).trans (pair.files 5)
  exact ⟨⟨ret.keepWord (by decide) (by decide) old.readWord,
    wordAt_of_eq (fd_pipes (by decide) (by decide)) ret.words output,
    reader',_,input,ret.before.external.freshPipe,held,rt,rs.trans rS,new,rfl,rfl,different⟩,
    ret.keepWord (by decide) (by decide) old.writeWord⟩

private theorem status_keeps (agree : SourceAgreement) {h s g t} (ret : PipeReturn .third h s)
    (mat : ForkMaterial g t) (three : WordAt t 0x451084 3)
    (ledger : pid1FdLedger ret.history = pid1FdLedger g)
    (bytes : ∀ a, BssFdAddress a → Control.gateByte ret.before a = Control.gateByte t a) :
    ForkMaterial h s ∧ WordAt s 0x451084 3 := by
  have old := mat.transport ledger bytes
  obtain ⟨f,g',i,o,rd,rt,rs,wr,wt,ws,apart⟩ := old.ends
  obtain ⟨f',rd',rt',rs'⟩ := ret.keepEnd_of_agreement agree rd rt
  obtain ⟨g'',wr',wt',ws'⟩ := ret.keepEnd_of_agreement agree wr wt
  exact ⟨⟨ret.keepWord (by decide) (by decide) old.input,ret.keepWord (by decide) (by decide) old.output,
    f',g'',i,o,rd',rt',rs'.trans rs,wr',wt',ws'.trans ws,apart⟩,ret.keepWord (by decide) (by decide)
      (wordAt_of_eq (fd_pipes (by decide) (by decide)) bytes three)⟩

/-- A launch end with its exact number, BSS address, access mode, and pipe target. -/
structure StoredEnd (h : List Edge) (s : KernelState) (addr fd : Nat) (mode : BitVec 32) : Prop where
  word : WordAt s addr fd
  slot : ∃ file id, pid1FdLedger h fd = some file ∧ file.target = .pipe id ∧ file.status = mode

theorem StoredEnd.transport {g h t s addr fd mode} (end_ : StoredEnd g t addr fd mode)
    (range : 0x451080 ≤ addr ∧ addr + 4 ≤ 0x451098) (ledger : pid1FdLedger h = pid1FdLedger g)
    (bytes : ∀ a, BssFdAddress a → Control.gateByte s a = Control.gateByte t a) : StoredEnd h s addr fd mode :=
  ⟨wordAt_of_eq (fd_pipes range.1 range.2) bytes end_.word,ledger ▸ end_.slot⟩

theorem StoredEnd.reader {h s addr fd} (end_ : StoredEnd h s addr fd 0) (fits : fd < 2^32) : ReaderWord h s addr :=
  let ⟨f,id,held,target,mode⟩ := end_.slot
  ⟨fd,f,id,fits,end_.word,held,target,mode⟩

/-- The two parent readers and the status writer that is closed before the marker read. -/
structure ParentEnds (h : List Edge) (s : KernelState) : Prop where
  output : StoredEnd h s 0x451088 4 0
  marker : StoredEnd h s 0x451090 6 0
  writer : StoredEnd h s 0x451094 7 1

theorem ParentEnds.transport {g h t s} («ends» : ParentEnds g t)
    (ledger : pid1FdLedger h = pid1FdLedger g)
    (bytes : ∀ a, BssFdAddress a → Control.gateByte s a = Control.gateByte t a) : ParentEnds h s :=
  ⟨ends.output.transport (by decide) ledger bytes,ends.marker.transport (by decide) ledger bytes,
   ends.writer.transport (by decide) ledger bytes⟩

private theorem PipeReturn.storedPair {which h s} (ret : PipeReturn which h s) {n}
    (pair : Pid1Prov.ForkPairReply ret.before ret.after_ which.fildes.toNat n (n+1)) :
    StoredEnd h s which.fildes.toNat n 0 ∧ StoredEnd h s (which.fildes.toNat+4) (n+1) 1 := by
  obtain ⟨rd,wr⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ForkAllocation ProvableZdr.Gate.Proof.Pid1Prov.pairWords) pair.words
  have read := (ret.ledgerFile n).trans (pair.files n)
  have write := (ret.ledgerFile (n+1)).trans (pair.files (n+1))
  simp only [Nat.ne_add_one,↓reduceIte] at read
  simp only [↓reduceIte] at write
  have range : 0x451080 ≤ which.fildes.toNat ∧ which.fildes.toNat + 8 ≤ 0x451098 := by cases which <;> decide
  exact ⟨⟨wordAt_of_eq (fd_pipes range.1 (by omega)) ret.words rd,_,_,read,rfl,rfl⟩,
    ⟨wordAt_of_eq (fd_pipes (by omega) (by omega)) ret.words wr,_,_,write,rfl,rfl⟩⟩

/-- Three successful replies install six distinct descriptor numbers between 2 and 7.
The unchanged ledgers between them force their order and identify both pairs at the fork. -/
theorem launchEnds_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s}
    (status : PipeReturn .third h s) (ok : s.regValue .rax = 0) :
    (ForkMaterial h s ∧ WordAt s 0x451084 3) ∧ ParentEnds h s := by
  obtain ⟨_,_,⟨out⟩,okO,sameO,bytesO⟩ := previousPipeReturn bss true
    status.prior status.source (here_pending status.call) status.issue status.caller
  obtain ⟨_,_,⟨input⟩,okI,sameI,bytesI⟩ := previousPipeReturn bss false
    out.prior out.source (here_pending out.call) out.issue out.caller
  obtain ⟨ri,wi,i⟩ := input.chosen okI
  obtain ⟨ro,wo,o⟩ := out.chosen okO
  obtain ⟨rs,ws,k⟩ := status.chosen ok
  have io := input.ordered_of_agreement agree out i o sameI
  have os := out.ordered_of_agreement agree status o k sameO
  obtain ⟨_,_,_,_,ti⟩ := i.tables
  obtain ⟨_,_,_,_,to_⟩ := o.tables
  obtain ⟨_,_,_,_,ts⟩ := k.tables
  have sorted := And.intro ti.choice.ordered (And.intro to_.choice.ordered ts.choice.ordered)
  have lo := i.range.1
  have hi := k.range.2
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ : ri = 2 ∧ wi = 3 ∧ ro = 4 ∧ wo = 5 ∧ rs = 6 ∧ ws = 7 := by omega
  have first := input_of_pair input i sameI bytesI
  obtain ⟨mat,three⟩ := output_of_pair agree out first o
  have result := status_keeps agree status mat three sameO bytesO
  obtain ⟨marker,writer⟩ := status.storedPair k
  have output : StoredEnd status.history status.before 0x451088 4 0 :=
    (out.storedPair o).1.transport (by decide) sameO bytesO
  obtain ⟨f,id,held,target,mode⟩ := output.slot
  obtain ⟨f',held',target',mode'⟩ := status.keepEnd_of_agreement agree held target
  exact ⟨result,⟨⟨status.keepWord (by decide) (by decide) output.word,f',id,held',target',mode'.trans mode⟩,
    marker,writer⟩⟩

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
