import ProvableZdr.Gate.Proof.EngineProjection.MemoryStops
import ProvableZdr.Gate.TraceProofs.MprotectReply

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory Extra.EngineReplay LinuxUserProofs.VM

/-- A malformed range packet always fails with an input error. -/
private theorem rangePacket (limit : Nat) (may : Errno → Bool) (answers : List Answer) :
    (∃ err : ReplyError, ∀ (k : KernelData) (cpu : CpuInfo), (RangeChoice.read limit may).run
      ⟨k,answers,[],none,cpu⟩ = .error (.input err)) ∨
    ∃ c : RangeChoice limit may, ∃ rest, answers = c.toAnswers ++ rest := by
  cases answers with
  | nil => exact .inl ⟨.missing, fun _ _ => rfl⟩
  | cons head tail =>
    cases head with
    | value n =>
      cases n with
      | zero => exact .inr ⟨.complete,tail,rfl⟩
      | succ _ => exact .inl ⟨.invalid,fun _ _ => rfl⟩
    | error err =>
      cases tail with
      | nil => exact .inl ⟨.missing,fun _ _ => rfl⟩
      | cons head rest =>
        cases head with
        | value pages =>
          by_cases fits : pages ≤ limit
          · by_cases ok : may err = true
            · exact .inr ⟨.failed err ⟨pages,fits⟩ ok,rest,rfl⟩
            · refine .inl ⟨.invalid, fun _ _ => ?_⟩
              simp [RangeChoice.read,readAnswer,ok]; rfl
          · refine .inl ⟨.invalid,fun _ _ => ?_⟩
            simp [RangeChoice.read,readAnswer,fits]; rfl
        | _ => exact .inl ⟨.invalid,fun _ _ => rfl⟩
    | _ => exact .inl ⟨.invalid,fun _ _ => rfl⟩

private theorem ordinaryProtect {k sid sp args} (choice : ProtectionChoice sp args) :
    Errno.restartCode? (Mprotect.effect k sid sp args choice).value = none := by
  cases valid : Mprotect.validate args with
  | some e =>
    simp only [Mprotect.effect,valid,Effect.returning]
    unfold Mprotect.validate at valid
    repeat' split at valid
    all_goals cases valid <;> rfl
  | none =>
    cases zero : args.length == 0 with
    | true => simp only [Mprotect.effect,valid,zero,↓reduceIte,Effect.returning]; rfl
    | false =>
      cases choice with
      | complete => simp only [Mprotect.effect,valid,zero,Bool.false_eq_true,↓reduceIte,Effect.returning]; split <;> first | rfl | (split <;> rfl)
      | failed e pages allowed =>
        simp only [Mprotect.mayFailWith,valid,Option.isSome_none,zero,Bool.false_or,
          List.contains_iff_mem,Mprotect.failureErrnos,List.mem_cons,List.not_mem_nil,or_false] at allowed
        rcases allowed with rfl | rfl | rfl | rfl <;> simp only [Mprotect.effect,valid,zero,Bool.false_eq_true,↓reduceIte,Effect.returning] <;> rfl

/-- A supported engine mprotect either rejects its packet or returns normally.
The pinned register policy selects PROT_READ | PROT_WRITE on every engine entry. -/
theorem mprotectSafe {h s w tid answers} (inv : Invariant installed h s w) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = Mprotect.number)
    (supported : Mprotect.supported (LinuxUserProofs.Memory.space s.external)
      (Mprotect.Arguments.decode (Engine.syscallArguments call.entry.context)) = true) :
    Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  let raw := Engine.syscallArguments call.entry.context
  let args := Mprotect.Arguments.decode raw
  let sp := LinuxUserProofs.Memory.space s.external
  have site := pendingSite inv image call
  have vm : s.external.currentSpace? = some sp := pendingSpace image call
  have curr : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?,site.current,site.found]
  have allowed := (inv.sourceFacts.machine.childCalls.engine.pending tid image.1 call image.2).1.args
  rw [number] at allowed
  have rwProt : raw.arg3 = Llama2c.PROT_RW := beq_iff_eq.mp (show (raw.arg3 == Llama2c.PROT_RW) = true from allowed)
  have nx : args.permissions.execute = false := by
    change (protectionPermissions raw.arg3).execute = false
    rw [rwProt]; rfl
  have clear : (privconst% ProvableZdr.Gate.TraceProofs.MprotectReply ProvableZdr.Gate.FrameProofs.noExecGap) s.external sp args = false := by
    change (_ && _ && args.permissions.execute && _) = false
    simp only [nx,Bool.and_false,Bool.false_and]
  have ran := (privconst% ProvableZdr.Gate.TraceProofs.MprotectReply ProvableZdr.Gate.FrameProofs.protect_body) curr vm site.kvm args answers
  change Mprotect.supported sp args = true at supported
  simp only [clear,Bool.false_eq_true,supported,↓reduceIte] at ran
  rw [pendingResult inv call pending,number]
  change Quiet.SafeResult (match Syscalls.execute s.external Mprotect.number raw answers profileCpu with
    | .error err => .ofStop (.syscall Mprotect.number.toNat) err
    | .ok r => Engine.completeSyscall P s tid r)
  rcases rangePacket (Mprotect.availablePages sp args) (Mprotect.mayFailWith args) answers with bad | valid
  · obtain ⟨err,parse⟩ := bad
    rw [parse] at ran
    have rejected : Syscalls.execute s.external Mprotect.number raw answers profileCpu = .error (.input err) :=
      runOutcome_release_error _ _ _ _ ran
    rw [rejected]
    trivial
  · obtain ⟨choice,rest,packet⟩ := valid
    rw [packet,(privconst% ProvableZdr.Gate.TraceProofs.MprotectReply ProvableZdr.Gate.FrameProofs.range_read)] at ran
    have exec := (privconst% ProvableZdr.Gate.TraceProofs.MprotectReply ProvableZdr.Gate.FrameProofs.release_protect) site (raw := raw) choice ran
    cases rest with
    | nil =>
      simp only [List.append_nil] at packet exec
      rw [← packet] at exec
      rw [exec]
      have ret := (privconst% ProvableZdr.Gate.TraceProofs.MprotectReply ProvableZdr.Gate.FrameProofs.protect_reply) site
        ((maskedSyscallNumber call.entry).trans number) rfl choice exec
        (Quiet.areasKept_of_source inv.sourceFacts.machine.childCalls.rseq _)
      obtain ⟨ref,atRef,task,_⟩ := pendingSyscall?_of ret.current ret.found ret.pending
      apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe ProvableZdr.Gate.Proof.replySafe.direct_safe)
        inv.sourceFacts.machine.childCalls.rseq
      exact ⟨ordinaryProtect choice,ref,atRef,(congrArg Task.signalPending task).trans ret.quiet,
        (congrArg Task.rseqNotify task).trans ret.refresh⟩
    | cons a rest =>
      rw [← packet] at exec
      rw [exec]
      trivial

end ProvableZdr.Gate.Proof.EngineProjectionCases
