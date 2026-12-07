import ProvableZdr.Gate.TraceProofs.MunmapReply
import ProvableZdr.Gate.TraceProofs.PrefixReplies
import LinuxUserProofs.Process.MprotectPair

namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Generated LinuxUserProofs.EngineProjection

/-- The range reply parser depends only on the answer list and the permitted
progress count. Its final context can differ from the input only in the suffix. -/
private theorem range_packet (limit : Nat) (may : Errno → Bool) (answers : List Answer) :
    (∃ err : Stop, ∀ (k : KernelData) (cpu : CpuInfo), (RangeChoice.read limit may).run
      ⟨k,answers,[],none,cpu⟩ = .error err) ∨
    ∃ c : RangeChoice limit may, ∃ rest, answers = c.toAnswers ++ rest := by
  cases answers with
  | nil => exact .inl ⟨.input .missing, fun _ _ => rfl⟩
  | cons head tail =>
    cases head with
    | value n =>
      cases n with
      | zero => exact .inr ⟨.complete,tail,rfl⟩
      | succ _ => exact .inl ⟨.input .invalid,fun _ _ => rfl⟩
    | error err =>
      cases tail with
      | nil => exact .inl ⟨.input .missing,fun _ _ => rfl⟩
      | cons head rest =>
        cases head with
        | value pages =>
          by_cases fits : pages ≤ limit
          · by_cases ok : may err = true
            · exact .inr ⟨.failed err ⟨pages,fits⟩ ok,rest,rfl⟩
            · refine .inl ⟨.input .invalid, fun _ _ => ?_⟩
              simp [RangeChoice.read,readAnswer,ok]; rfl
          · refine .inl ⟨.input .invalid,fun _ _ => ?_⟩
            simp [RangeChoice.read,readAnswer,fits]; rfl
        | _ => exact .inl ⟨.input .invalid,fun _ _ => rfl⟩
    | _ => exact .inl ⟨.input .invalid,fun _ _ => rfl⟩

private theorem range_read {limit may} (ch : RangeChoice limit may) (rest : List Answer) (k : KernelData) (cpu : CpuInfo) :
    (RangeChoice.read limit may).run ⟨k,ch.toAnswers ++ rest,[],none,cpu⟩ =
      .ok (ch,⟨k,rest,[],none,cpu⟩) := by
  cases ch with
  | complete => rfl
  | failed err n ok =>
    simp [RangeChoice.read,RangeChoice.toAnswers,readAnswer,n.property,ok]
    rfl

private theorem protect_tables (k : KernelData) (sid : AddressSpaceId) {sp args} (ch : ProtectionChoice sp args) :
    let u := (Mprotect.effect k sid sp args ch).kernel
    u = {k with spaces := u.spaces} := by
  cases valid : Mprotect.validate args <;> cases zero : args.length == 0 <;> cases ch <;>
    simp only [Mprotect.effect,valid,zero,Bool.false_eq_true,↓reduceIte,Effect.returning,Mprotect.protect,KernelData.modifySpace] <;>
    first | rfl | split <;> rfl

private theorem protect_selected {k : KernelData} {t sp args} (ch : ProtectionChoice sp args)
    (task : k.currentTask? = some t) (vm : k.currentSpace? = some sp) :
    (Mprotect.effect k t.space sp args ch).kernel.currentSpace? = some (protectedSpace sp args ch) := by
  have update (u : KernelData) (f : AddressSpace → AddressSpace) {prior : AddressSpace}
      (row : u.currentTask? = some t) (mapped : u.currentSpace? = some prior) :
      (u.modifySpace t.space f).currentSpace? = some (f prior) := by
    have eqId : LinuxUserProofs.Memory.spaceId u = t.space := by simp [LinuxUserProofs.Memory.spaceId,row]
    rw [← eqId, LinuxUserProofs.Execution.modifySpace_currentSpace, mapped]
    rfl
  cases valid : Mprotect.validate args <;> cases zero : args.length == 0 <;> cases ch <;>
    simp only [Mprotect.effect,protectedSpace,valid,zero,Option.isSome,Bool.false_or,Bool.true_or,↓reduceIte,
      Bool.false_eq_true,Effect.returning,Mprotect.protect]
    <;> first | exact vm | exact update _ _ task vm | (split <;> first | exact update _ _ task (update _ _ task vm) | exact update _ _ task vm)

private theorem protect_value {rho a b j s args} (rel : ChildSpace rho a b j s) (ch : ProtectionChoice a args)
    (jk sk : KernelData) (jt st : AddressSpaceId) :
    (Mprotect.effect jk jt a args ch).value = (Mprotect.effect sk st b args (rel.mprotectChoice ch)).value := by
  cases valid : Mprotect.validate args <;> cases zero : args.length == 0 <;> cases ch <;>
    simp only [Mprotect.effect,valid,zero,↓reduceIte,Bool.false_eq_true,ChildSpace.mprotectChoice,
      Effect.returning,rel.mprotect_available,rel.mappedPrefix_eq]

private abbrev outcome (args : Mprotect.Arguments) : SysM Outcome := Outcome.returns <$> Mprotect.execute args

private def noExecGap (k : KernelData) (sp : AddressSpace) (args : Mprotect.Arguments) : Bool :=
  (Mprotect.validate args).isNone && args.length != 0 && args.permissions.execute && Mprotect.reachesNoExecFile k sp args

private abbrev gapReason := "mprotect PROT_EXEC of a file on a noexec mount"

private theorem protect_body {k : KernelData} {task sp} (current : k.currentTask? = some task)
    (vm : k.currentSpace? = some sp) (noKvm : NoKvm k) (args : Mprotect.Arguments)
    (answers : List Answer) :
    (outcome args).run ⟨k,answers,[],none,profileCpu⟩ =
      if noExecGap k sp args then .error (.gap gapReason) else if Mprotect.supported sp args then
        (do let (ch,next) ← (RangeChoice.read (Mprotect.availablePages sp args) (Mprotect.mayFailWith args)).run
              ⟨k,answers,[],none,profileCpu⟩
            let eff := Mprotect.effect k task.space sp args ch
            pure (.returns eff.value, {next with kernel := eff.kernel}))
      else .error .unsupported := by
  have apic : k.driverProtects task.space args.address.toNat (Range.byteLength args.length) = false := by
    simp [KernelData.driverProtects,Kvm.State.apicOverlaps,noKvm.vms]
  unfold outcome
  simp only [Functor.map,StateT.map,StateT.run]
  cases blocked : noExecGap k sp args <;> cases supported : Mprotect.supported sp args <;>
    unfold noExecGap at blocked <;>
    simp only [getCurrentTask,getAddressSpace,Mprotect.execute,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,
      pure,StateT.pure,Except.pure,Except.bind,current,vm,apic,Bool.and_false,Bool.false_eq_true,Bool.not_false,
      Bool.not_true,blocked,supported,↓reduceIte]
  all_goals
    cases parsed : (RangeChoice.read (Mprotect.availablePages sp args) (Mprotect.mayFailWith args)
      ⟨k,answers,[],none,profileCpu⟩) <;> rfl

private theorem release_protect {s tid t e sp raw answers rest} (site : StartupCall.Pending s tid t e)
    (ch : ProtectionChoice sp (Mprotect.Arguments.decode raw))
    (ran : (outcome (Mprotect.Arguments.decode raw)).run ⟨s.external,answers,[],none,profileCpu⟩ =
        .ok (.returns (Mprotect.effect s.external t.space sp _ ch).value,
          ⟨(Mprotect.effect s.external t.space sp _ ch).kernel,rest,[],none,profileCpu⟩)) :
    Syscalls.execute s.external Mprotect.number raw answers profileCpu =
      if rest = [] then .ok (Mprotect.effect s.external t.space sp _ ch).toResult else .error (.input .extra) := by
  let eff := Mprotect.effect s.external t.space sp _ ch
  have tables := protect_tables s.external t.space ch
  have kept : eff.kernel = {s.external with spaces := eff.kernel.spaces} := tables
  have kvm : NoKvm eff.kernel := by rw [kept]; exact ⟨site.kvm.files,site.kvm.vms⟩
  have present : eff.kernel.currentTask?.isSome = true := by
    rw [kept]
    change s.external.currentTask?.isSome = true
    simp [KernelData.currentTask?,site.current,site.found]
  exact runOutcome_release_rest _ _ answers rest (outcome _) _ ran kvm.allKvmReferenced present

private theorem protect_dispatch {s tid t e raw answers sp} (site : StartupCall.Pending s tid t e)
    (vm : s.external.currentSpace? = some sp) :
    (∃ err, Syscalls.execute s.external Mprotect.number raw answers profileCpu = .error err) ∨
    ∃ ch : ProtectionChoice sp (Mprotect.Arguments.decode raw),
      let eff := Mprotect.effect s.external t.space sp (Mprotect.Arguments.decode raw) ch
      answers = ch.toAnswers ∧ Mprotect.supported sp (Mprotect.Arguments.decode raw) = true ∧
      Syscalls.execute s.external Mprotect.number raw answers profileCpu = .ok eff.toResult := by
  let args := Mprotect.Arguments.decode raw
  have curr : s.external.currentTask? = some t := by simp [KernelData.currentTask?,site.current,site.found]
  have ran := protect_body curr vm site.kvm args answers
  change (∃ err, runOutcome s.external answers (withDriverReleaseOnReturn (outcome args)) profileCpu = .error err) ∨ _
  by_cases blocked : noExecGap s.external sp args = true
  · simp only [blocked,↓reduceIte] at ran
    exact .inl ⟨_,runOutcome_release_error _ _ _ _ ran⟩
  simp only [blocked,Bool.false_eq_true,↓reduceIte] at ran
  cases sup : Mprotect.supported sp args with
  | false =>
    simp only [sup,Bool.false_eq_true,↓reduceIte] at ran
    exact .inl ⟨_,runOutcome_release_error _ _ _ _ ran⟩
  | true =>
    simp only [sup,↓reduceIte] at ran
    rcases range_packet (Mprotect.availablePages sp args) (Mprotect.mayFailWith args) answers with bad | valid
    · obtain ⟨err,parsed⟩ := bad
      rw [parsed] at ran
      exact .inl ⟨_,runOutcome_release_error _ _ _ _ ran⟩
    · obtain ⟨ch,rest,packet⟩ := valid
      rw [packet,range_read] at ran
      have complete := release_protect site (raw := raw) ch ran
      cases rest with
      | nil =>
        simp only [List.append_nil] at packet complete
        exact .inr ⟨ch,packet,rfl,packet ▸ complete⟩
      | cons a rest =>
        exact .inl ⟨.input .extra,packet ▸ complete⟩

private theorem protect_accepts {s tid t e raw sp} (site : StartupCall.Pending s tid t e)
    (vm : s.external.currentSpace? = some sp) (admissible : noExecGap s.external sp (Mprotect.Arguments.decode raw) = false)
    (supported : Mprotect.supported sp (Mprotect.Arguments.decode raw) = true)
    (ch : ProtectionChoice sp (Mprotect.Arguments.decode raw)) :
    Syscalls.execute s.external Mprotect.number raw ch.toAnswers profileCpu =
      .ok (Mprotect.effect s.external t.space sp _ ch).toResult := by
  have curr : s.external.currentTask? = some t := by simp [KernelData.currentTask?,site.current,site.found]
  have ran := protect_body curr vm site.kvm (Mprotect.Arguments.decode raw) ch.toAnswers
  have parsed := range_read ch [] s.external profileCpu
  simp only [List.append_nil] at parsed
  simp only [admissible,Bool.false_eq_true,supported,↓reduceIte,parsed] at ran
  exact release_protect (rest := []) site ch ran

private theorem protect_reply {s tid t e raw answers sp} (site : StartupCall.Pending s tid t e)
    (number : e.context.get .rax &&& 0xffffffff = Mprotect.number) (args : raw = Engine.syscallArguments e.context)
    (ch : ProtectionChoice sp (Mprotect.Arguments.decode raw))
    (exec : Syscalls.execute s.external Mprotect.number raw answers profileCpu =
      .ok (Mprotect.effect s.external t.space sp _ ch).toResult)
    (areas : Rseq.areasKept s.external (Mprotect.effect s.external t.space sp _ ch).kernel = true) :
    let eff := Mprotect.effect s.external t.space sp _ ch
    ReturningReply s tid e answers eff.kernel t e eff.value [] := by
  intro eff
  have ht := protect_tables s.external t.space ch
  refine ⟨?_,(congrArg KernelData.current ht).trans site.current,?_,site.phase,site.quiet,site.refresh,areas⟩
  · rwa [number,← args]
  · exact (congrArg (fun k : KernelData => k.task? tid) ht).trans site.found

end ProvableZdr.Gate.FrameProofs
