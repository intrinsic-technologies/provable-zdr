import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsHistoryBase

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

def value : LimitCall → Nat
  | .stack => deployStackLimit
  | .core => 0
  | .nofile => Llama2c.nofileLimit
  | .addressSpace => Llama2c.asLimit
  | .data => Llama2c.dataLimit

/-- Three sites store immediate constants. AS and DATA take their limit
from the immediately preceding MOVABS to RAX. -/
def word (c : LimitCall) (s : KernelState) : BitVec 64 :=
  match c with
  | .addressSpace | .data => s.regValue .rax
  | _ => BitVec.ofNat 64 (value c)

def address (c : LimitCall) (second : Bool) : BitVec 64 :=
  0x4479d0 + c.storeOffset second

private noncomputable def site (c : LimitCall) (second : Bool) :=
  (postBody? (c.storePc second)).get (by cases c <;> cases second <;> rfl)

/-- A physical store from one of the ten measured instructions installs all
eight bytes in the current child's own user address space. -/
theorem stored_frame {s u tid p i es} (c : LimitCall) (second : Bool) (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP.toNat = c.storePc second) (step : Engine.step P s (.run i) = .next u es) :
    taskBytes u tid (address c second).toNat (leBytes 8 (word c s).toNat) ∧
      u.regValue .rax = s.regValue .rax ∧
      ∀ j : Fin 8, taskByte u tid ((address c (!second)).toNat + j.val) =
        taskByte s tid ((address c (!second)).toNat + j.val) := by
  let row := site c second
  have position : postBody? (c.storePc second) = some row := by cases c <;> cases second <;> rfl
  have valid := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupOperands
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState.body_valid) position path ref pc
  obtain ⟨_,ran,_,_,eff,written,_⟩ := post_body_step row held ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc valid
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have sp : s.regValue .rsp = 0x4479d0 := by
    change stackPtr s = _
    rw [path.stack_at ref,pc,setupSp,ite_eq_right (by cases c <;> cases second <;> decide)]
  have mode : row.access = .store (c.storeOffset second) := by cases c <;> cases second <;> rfl
  rw [mode] at valid
  change (s.regValue .rsp + c.storeOffset second).toNat + 8 ≤ _ ∧
    Accessible .Memory_Write s.external (s.regValue .rsp + c.storeOffset second) 8 at valid
  rw [sp] at valid
  have same := written.trans (CallSetup.applyWrites_byteStores _ _)
  have cur : u.external.UserExecution tid := by
    rw [same]
    exact ⟨⟨ref.present⟩,ref.selected,ref.user,ref.spacePresent⟩
  have read : Readable u.external (address c second) 8 := by
    refine ⟨by cases c <;> cases second <;> decide, fun n hn => ?_⟩
    obtain ⟨m,mapped,writable⟩ := valid.2 n hn
    refine ⟨m,?_,?_⟩
    · rw [same]; exact mapped
    · change m.pagePermissions.write = true at writable
      simp [Machine.Platform.access,AddressSpace.Permissions.allows,writable]
  have stored : memLoad u.external (s.regValue .rsp + c.storeOffset second) 64 = word c s := by
    cases c <;> cases second <;> exact eff.writes
  rw [sp] at stored
  have bound : (address c second).toNat + 8 ≤ AddressSpace.userAddressLimit := by cases c <;> cases second <;> decide
  refine ⟨taskBytes_of_operand (n := 8) cur (word c s) bound read stored,?_,?_⟩
  · exact eff.agrees.agree (.reg 0) (by
      cases c <;> cases second <;> change Component.reg 0 ∉ [Component.mem _ _,.rip] <;> simp) rfl

  · have cls := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Body
        ProvableZdr.Gate.Proof.Sub.ChildExecPath.body_write_class) position written
    rw [mode] at cls
    obtain ⟨_,v,put⟩ := cls
    rw [sp] at put
    have disjoint : ∀ k b, ∀ n j : Fin 8,
        (address k b + BitVec.ofNat 64 n.val).toNat % BackingStore.pageSize ≠
        ((address k (!b)).toNat + j.val) % BackingStore.pageSize := by
      intro k b
      cases k <;> cases b <;> decide +kernel
    exact fun j => taskByte_word_apart v put (fun n => disjoint c second n j)

theorem stored {s u tid p i es} (c : LimitCall) (second : Bool) (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP.toNat = c.storePc second) (step : Engine.step P s (.run i) = .next u es) :
    taskBytes u tid (address c second).toNat (leBytes 8 (word c s).toNat) ∧
      u.regValue .rax = s.regValue .rax := by
  have frame := stored_frame c second path held ref pc step
  exact ⟨frame.1,frame.2.1⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

/-- The AS and DATA stores read the full immediate from the preceding MOVABS. -/
theorem movabs {s u tid p i es} (c : LimitCall) (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (atMove : (c = .addressSpace ∧ s.RIP.toNat = 0x404594) ∨
      (c = .data ∧ s.RIP.toNat = 0x4045c9)) (step : Engine.step P s (.run i) = .next u es) :
    word c u = BitVec.ofNat 64 (value c) ∧ u.RIP.toNat = c.storePc false := by
  let runAt (a : Nat) (site : PostBodySite a) (atSite : postBody? a = some site)
      (position : s.RIP.toNat = a) := post_body_step site held ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) position
    ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupOperands
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState.body_valid) atSite path ref position)
  rcases atMove with ⟨rfl,pc⟩ | ⟨rfl,pc⟩
  · let row := (postBody? 0x404594).get (by rfl)
    obtain ⟨_,ran,_,ip,eff,_,_⟩ := runAt _ row rfl pc
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
    exact ⟨eff.writes,congrArg BitVec.toNat ip⟩
  · let dataRow := (postBody? 0x4045c9).get (by rfl)
    obtain ⟨_,ran,_,ip,eff,_,_⟩ := runAt _ dataRow rfl pc
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
    exact ⟨eff.writes,congrArg BitVec.toNat ip⟩

private theorem append_bytes {s tid a xs ys} (low : taskBytes s tid a xs)
    (high : taskBytes s tid (a + xs.length) ys) : taskBytes s tid a (xs ++ ys) := by
  intro n inside
  by_cases first : n < xs.length
  · rw [List.getElem_append_left first]
    exact low n first
  · rw [List.getElem_append_right (by omega : xs.length ≤ n)]
    simp only [List.length_append] at inside
    have eq : a + n = a + xs.length + (n - xs.length) := by omega
    rw [eq]
    exact high _ (by omega)

/-- The final store leaves the complete syscall ABI pair in the tracked child.
CORE writes the soft word last. The other four write the hard word last. -/
theorem pair_after_store {s u tid p i es} (c : LimitCall) (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP.toNat = c.storePc true) (step : Engine.step P s (.run i) = .next u es)
    (reg : word c s = BitVec.ofNat 64 (value c))
    (first : taskBytes s tid (address c false).toNat (leBytes 8 (value c))) :
    taskBytes u tid 0x447bb0 (Syscalls.Prlimit64.encode (fixedLimit (value c))) := by
  obtain ⟨last,_,other⟩ := stored_frame c true path held ref pc step
  have repr : (BitVec.ofNat 64 (value c)).toNat = value c := by cases c <;> rfl
  rw [reg,repr] at last
  have kept : taskBytes u tid (address c false).toNat (leBytes 8 (value c)) := by
    intro n inside
    exact (other ⟨n,by simpa only [leBytes,List.length_map,List.length_range] using inside⟩).trans
      (first n inside)
  cases c <;> first | exact append_bytes kept last | exact append_bytes last kept

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack

private theorem readPrefix_eq {space : AddressSpace} {backing : BackingStore} {a : Nat} (bytes : List UInt8)
    (point : ∀ n (lt : n < bytes.length), AddressSpace.isUserAddress (a + n) = true ∧
      space.readByte? backing .read (a + n) = some bytes[n]) :
    (space.readPrefix backing .read a bytes.length).bytes = bytes := by
  induction bytes generalizing a with
  | nil => rfl
  | cons b rest ih =>
    have first := point 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at first
    have tail := ih (a := a + 1) fun n lt => by
      have after := point (n + 1) (by simpa using lt)
      simpa only [Nat.add_assoc,Nat.add_comm 1 n,List.getElem_cons_succ] using after
    simp [AddressSpace.readPrefix,first.1,first.2,tail]

/-- The pointwise reads in a nonempty child buffer determine the bytes archived
by the trace, including when a different task is scheduled. -/
theorem memory_of_taskBytes {s tid a} {bytes : List UInt8}
    (nonempty : 0 < bytes.length) (read : taskBytes s tid a bytes) :
    memory s tid a bytes.length = some (octets bytes) := by
  have one := read 0 nonempty
  cases task : s.external.task? tid with
  | none => simp [taskByte,task] at one
  | some t =>
    cases space : s.external.space? t.space with
    | none => simp [taskByte,task,space] at one
    | some vm =>
      have full := readPrefix_eq (a := a) (space := vm) (backing := s.external.backing) bytes fun n lt => by
        have byte := read n lt
        simp only [taskByte,task,space,Option.bind_eq_bind,Option.bind_some] at byte
        split at byte
        next user => exact ⟨user,byte⟩
        next => contradiction
      simp [memory,task,space,full,guard]

theorem memory_of_pair {s tid} (c : LimitCall)
    (read : taskBytes s tid 0x447bb0 (Syscalls.Prlimit64.encode (fixedLimit (value c)))) :
    memory s tid 0x447bb0 16 = some (octets (Syscalls.Prlimit64.encode (fixedLimit (value c)))) := by
  exact memory_of_taskBytes (by cases c <;> decide) read

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath Sub.ExecIsolation

/-- A zero reply on the archived setup walk supplies the resource-limit Site.
Only the caller identity and its two physical words need to follow this
invocation through the shared wrapper. -/
theorem site_of_caller {tid p j} {e : Edge} (c : LimitCall)
    (frame : SetupFrame e.before tid p) (held : Holds rules tid p (.setup j) e.before)
    (caller : LimitCaller e.before tid c 0x447bb0)
    (bytes : taskBytes e.before tid 0x447bb0 (Syscalls.Prlimit64.encode (fixedLimit (value c))))
    {answers raw} (reply : e.decision = .reply answers) (seen : e.call = some ⟨tid,302,raw,some 0⟩) :
    Sub.KfFields.ExecLimits.Site tid e (c.resource.toNat,value c) := by
  obtain ⟨call,_,nr,args,_⟩ := Contracts.Attempt.call_reply reply seen
  change raw = Engine.syscallArguments call.entry.context at args
  have saved : taskResume? e.before tid = some (entryView call.entry) :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have pos := (pending_post .limit rfl held frame.saved.dupNumber call nr.symm).2.1
  change call.entry.returnPoint.rip.toNat = 0x400138 at pos
  obtain ⟨_,pid,resource,pointer⟩ := caller.arguments call pos
  have zero := (frame.path.limits _ saved).output (.inr ⟨rfl,pos⟩)
  refine ⟨answers,⟨tid,302,raw,some 0⟩,reply,seen,rfl,?_,?_,?_,?_,?_⟩
  · exact args ▸ pid
  · exact args ▸ congrArg BitVec.toNat resource
  · rw [args,pointer]; decide
  · exact args ▸ zero
  · rw [args,pointer]; exact memory_of_pair c bytes

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords
