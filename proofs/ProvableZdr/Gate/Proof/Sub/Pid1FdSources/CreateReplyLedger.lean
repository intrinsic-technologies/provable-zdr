import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CreateSlotFree

/-! # The ledger installed by a successful LOAD

The archived reply gives the slot classes at the next source. Its exclusive
create installed a regular file at the returned number. Only slot 2 admits
inode 7, so the lowest-free rule also recovers the two occupied lower slots.
-/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Sub.Pid1OpenSites

private theorem choice_install {s : KernelState} {rs : Open.Resources} {t tbl}
    (row : s.external.task? pid1 = some t) (tab : s.external.fileTable? t.fileTable = some tbl)
    (id : rs.fileTableId = t.fileTable) (ch : Open.Choice s.external rs Files.createRequest)
    (ok : 0 ≤ (Open.effect s.external rs Files.createRequest ch).value.toInt) :
    ∃ fd f, (Open.effect s.external rs Files.createRequest ch).value = BitVec.ofNat 64 fd ∧
      descriptorFile? {s with external := (Open.effect s.external rs Files.createRequest ch).kernel}
        pid1 fd = some f ∧ f.target = .file s.external.freshFile ∧
      (Open.effect s.external rs Files.createRequest ch).kernel.fileSystem.nextFile = s.external.freshFile + 1 := by
  cases ch with
  | openedExisting _ _ _ _ _ lookup _ _ _ _ =>
    exact ((privconst% ProvableZdr.Gate.Proof.Files.Open ProvableZdr.Gate.Proof.Files.create_not_existing) lookup).elim
  | created res _ _ parent name md _ inode _ =>
    refine ⟨res.descriptor,⟨.file s.external.freshFile,0,Open.openStatus Files.createRequest.flags⟩,rfl,?_,rfl,rfl⟩
    have lookup (fs : FileSystem) (file : OpenFile) (flag : Bool) :
        descriptorFile? {s with external := (({s.external with fileSystem := fs} : KernelData).installOpenFile
            rs.fileTableId res.descriptor file flag)} pid1 res.descriptor = some file := by
      rw [id,descriptorFile?_installed s {s.external with fileSystem := fs} row tab,ite_eq_left rfl]
    exact lookup _ _ _
  | failed err why =>
    change 0 ≤ err.result.toInt at ok
    have repr := VM.Syscalls.Errno.result_toNat err
    have bound := err.property
    rw [BitVec.toInt_eq_toNat_cond,repr] at ok
    split at ok <;> omega

private theorem model_index {s : KernelState} («slots» : Pid1FdsSlots s) {n f}
    (held : descriptorFile? s pid1 n = some f) (kind : f.target = .file 7) : n = 2 := by
  obtain ⟨zero,one,_,three,four,five,six,seven,high⟩ := «slots»
  have other {i} {P : OpenTarget → Prop} (slot : Pid1OptionalDescriptor s i P) (never : ¬ P (.file 7)) :
      n ≠ i := by
    rintro rfl
    rcases slot with free | ⟨a,found,target⟩
    · simp [held] at free
    · cases Option.some.inj (held.symm.trans found)
      exact never (kind ▸ target)
  have small : n < 8 := Nat.lt_of_not_ge fun ge => by rw [high n ge] at held; cases held
  have mem := List.mem_range.mpr small
  change n ∈ [0,1,2,3,4,5,6,7] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (other zero (by simp) rfl).elim
  · exact (other one (by simp) rfl).elim
  · rfl
  · exact (other three (by simp) rfl).elim
  · exact (other four (by simp) rfl).elim
  · exact (other five (by simp) rfl).elim
  · exact (other six (by simp) rfl).elim
  · exact (other seven (by simp) rfl).elim

/-- A successful measured create returns 2, installs inode 7 in that slot and
leaves the two boot descriptors occupied. Both source records are archived
when this result is used later in the serving or cleanup path. -/
theorem successful_create_slots_of_agreement (agree : SourceAgreement) {h s w answers u es c n}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (after : Pid1FdsSlots u)
    (only : OnlyModelFile ⟨s,.reply answers,u,es⟩) (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 2)
    (ptr : c.args.arg1 = 0x4070ef) (flags : c.args.arg2 = 0x800c1) (mode : c.args.arg3 = 0o444)
    (result : c.result = some n) (ok : 0 ≤ n) :
    n = 2 ∧ (pid1FdLedger h 0).isSome = true ∧ (pid1FdLedger h 1).isSome = true ∧
      ∃ f, descriptorFile? u pid1 2 = some f ∧ f.target = .file 7 := by
  have pend := Contracts.Attempt.call_reply rfl seen
  rw [pid] at pend
  obtain ⟨ref,pending,number,args,_⟩ := pend
  have rawNr : Engine.syscallNumber ref.entry.context = 2 := BitVec.eq_of_toNat_eq (number.symm.trans nr)
  obtain ⟨_,cur,t,tbl,row,tab,r,run,fin⟩ := fdReply_run inv src.machine step pending (by rw [rawNr]; decide)
  rw [rawNr,← args] at run
  obtain ⟨r',ran,done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen pid
  rw [nr] at ran
  obtain rfl := Except.ok.inj (ran.symm.trans run)
  have layout := inv.endpoint.refined.machine.images
  obtain ⟨_,_,_,sp,_,vm,_⟩ := layout.source
  have active : s.external.currentTask? = some t := by simp [KernelData.currentTask?,cur,row]
  obtain ⟨rs,ch,tableId,_,_,_,_,kernel,out⟩ := Files.create_dispatch_tables layout inv.endpoint.noKvm
    active (layout.taskSpace t row) vm ptr flags mode run
  have tasks := (Files.open_dispatch_tables run).1
  have quiet : ∀ t, r'.kernel.task? pid1 = some t → t.signalPending = false := fun t got => inv.endpoint.pid1Quiet.not_pending
    (show s.external.task? pid1 = some t from by simpa only [KernelData.task?,tasks] using got)
  have value := Files.quiet_reply_result seen pid out quiet done_
  rw [result] at value
  have val := Option.some.inj value
  obtain ⟨fd,f,ret,installed,kind,moved⟩ := choice_install row tab tableId ch (val ▸ ok)
  obtain ⟨fs,parent,name,md,tree⟩ := Files.good_create_effect inv.endpoint.pid1Process inv.endpoint.pid1Quiet
    step seen pid nr flags result ok only
  have eight : u.external.fileSystem.nextFile = 8 := by rw [tree]; rfl
  rw [(Files.quiet_complete_frame out quiet done_).filesystem,kernel,moved] at eight
  have model : f.target = .file 7 := kind.trans (congrArg OpenTarget.file (Nat.succ.inj eight))
  rw [← kernel] at installed
  obtain ⟨g,got,_,kept⟩ := fin.descriptor_forth (s := {s with external := r'.kernel}) installed
  have target : g.target = .file 7 := (kept.eq ⟨by rw [model]; nofun,by rw [model]; nofun,by rw [model]; nofun⟩).trans model
  obtain rfl := model_index after got target
  rw [ret] at val
  have two : n = 2 := val
  obtain ⟨r2,v,ran2,out2,err | ⟨i,b,value,low,now,_⟩⟩ :=
    ledger_open inv src.machine step pending rawNr (agree inv src)
  all_goals rw [← args] at ran2
  all_goals cases Except.ok.inj (run.symm.trans ran2)
  all_goals cases Outcome.returns.inj (out.symm.trans out2)
  · rw [ret] at err
    cases err.1
  · have small : i < 8 := Nat.lt_of_not_ge fun ge => by
      obtain ⟨eq,_⟩ := fdReply_run inv src.machine step pending (by rw [rawNr]; decide)
      rw [eq] at now
      change descriptorFile? u pid1 i = some b at now
      rw [after.2.2.2.2.2.2.2.2 i ge] at now
      cases now
    have eq := congrArg BitVec.toNat (value.symm.trans ret)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)] at eq
    have index : i = 2 := eq
    rw [index] at low
    exact ⟨two,low.2 0 (by decide),low.2 1 (by decide),g,got,target⟩

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
