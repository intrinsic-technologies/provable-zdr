import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises
import ProvableZdr.Gate.TraceProofs.MprotectReply

/-! N0 of the network premise.
munmap and read-write mprotect replies commute with a network step. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs
open LinuxUserProofs.EngineProjection

/-- A network step preserves both the selected pending caller and its actual address space. -/
theorem networkVmSites {h s u tid t e id event log} (src : SourceFacts h s)
    (engine : EngineAt s tid) (selected : s.external.current = some tid)
    (row : s.external.task? tid = some t) (phase : t.phase = .syscall e)
    (quiet : t.signalPending = false) (step : Engine.step P s (.network id event) = .next u log) :
    StartupCall.Pending s tid t e ∧ StartupCall.Pending u tid t e ∧
    ∃ sp, s.external.currentSpace? = some sp ∧ u.external.currentSpace? = some sp := by
  have view := network_view step
  obtain ⟨tasks,spaces,_,current,_⟩ := network_child_tables step
  have afterRow : u.external.task? tid = some t := by simpa only [KernelData.task?,tasks] using row
  obtain ⟨_,facts⟩ := src.machine.procs
  have before : StartupCall.Pending s tid t e :=
    ⟨selected,row,phase,src.machine.seccomp _ _ row,quiet,src.machine.childCalls.refresh facts.tasks row,src.machine.pid1.noKvm⟩
  refine ⟨before,⟨current.trans selected,afterRow,phase,before.filters,quiet,before.refresh,network_noKvm before.kvm view⟩,?_⟩
  cases atSpace : s.external.space? t.space with
  | none =>
    have exe := engine.2
    simp [row,atSpace] at exe
  | some sp =>
    have mapped : s.external.currentSpace? = some sp := by
      simp [KernelData.currentSpace?,KernelData.currentTask?,selected,row,atSpace]
    exact ⟨sp,mapped,by
      simpa only [KernelData.currentSpace?,KernelData.currentTask?,current,selected,Option.bind_some,afterRow,
        KernelData.space?,spaces] using atSpace⟩

/-- A munmap reply chooses the same progress or error packet in the common address space.
The handler changes only spaces. The source machine has no rseq registrations. -/
private theorem networkUnmap {s u tid t e sp answers next events}
    (before : StartupCall.Pending s tid t e) (after : StartupCall.Pending u tid t e)
    (mapped : s.external.currentSpace? = some sp) (same : u.external.currentSpace? = some sp)
    (unregistered : NoRseq s) (number : e.context.get .rax &&& 0xffffffff = Munmap.number)
    (reply : Engine.step P u (.reply answers) = .next next events) :
    ∃ old es, Engine.step P s (.reply answers) = .next old es := by
  let args := Munmap.Arguments.decode (Engine.syscallArguments e.context)
  let entry : PendingEntry u tid t e := ⟨after.current,after.found,after.phase,after.filters⟩
  obtain ⟨r,raw,guard⟩ := entry.accepted reply
  rw [number, (privconst% ProvableZdr.Gate.TraceProofs.MunmapReply ProvableZdr.Gate.FrameProofs.unmap_dispatch) after] at raw
  have untagged : Munmap.validOnlyUntagged args = false :=
    (privconst% ProvableZdr.Gate.TraceProofs.MunmapReply ProvableZdr.Gate.FrameProofs.unmap_untagged) raw
  obtain ⟨ch,packet⟩ := LinuxUserProofs.Syscalls.munmap_run_success u.external args answers
    ((privconst% ProvableZdr.Gate.TraceProofs.MunmapReply ProvableZdr.Gate.FrameProofs.unmap_apic) after.kvm args) untagged r raw
  have atU : u.external.currentSpace? = some (LinuxUserProofs.Memory.space u.external) := by
    simp [LinuxUserProofs.Memory.space,same]
  have atS : s.external.currentSpace? = some (LinuxUserProofs.Memory.space u.external) := mapped.trans (same.symm.trans atU)
  have effectAt {v : KernelState} (site : StartupCall.Pending v tid t e)
      (vm : v.external.currentSpace? = some (LinuxUserProofs.Memory.space u.external)) :
      execute v.external Munmap.number (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) =
        .ok (Munmap.effect v.external (LinuxUserProofs.Memory.spaceId v.external) args ch).toResult := by
    have eqSpace : LinuxUserProofs.Memory.space v.external = LinuxUserProofs.Memory.space u.external := by
      change (v.external.currentSpace?).getD _ = _
      rw [vm]; rfl
    rw [(privconst% ProvableZdr.Gate.TraceProofs.MunmapReply ProvableZdr.Gate.FrameProofs.unmap_dispatch) site,packet]
    clear packet
    revert ch
    rw [← eqSpace] at vm ⊢
    exact fun ch => LinuxUserProofs.Syscalls.munmap_run_answers _ args ch
      ((privconst% ProvableZdr.Gate.TraceProofs.MunmapReply ProvableZdr.Gate.FrameProofs.unmap_apic) site.kvm args) untagged vm
  let eff := Munmap.effect s.external (LinuxUserProofs.Memory.spaceId s.external) args ch
  have tables : eff.kernel = {s.external with spaces := eff.kernel.spaces} :=
    (privconst% ProvableZdr.Gate.TraceProofs.MunmapReply ProvableZdr.Gate.FrameProofs.unmap_tables) _ ch
  have normal := accepted_return_normal entry (number ▸ effectAt after atU) reply
  have value : eff.value =
      (Munmap.effect u.external (LinuxUserProofs.Memory.spaceId u.external) args ch).value := by
    dsimp only [eff]
    cases ch <;> simp only [Munmap.effect] <;> split <;> rfl
  exact ⟨_,_,VM.engine_reply_returns _ _ _ _ _ _ _ _ _ before.current before.found before.phase before.filters
    (number ▸ effectAt before atS) rfl (value ▸ normal) ((congrArg KernelData.current tables).trans before.current)
    ((congrArg (fun k : KernelData => k.task? tid) tables).trans before.found) before.phase before.quiet
    before.refresh (Quiet.areasKept_of_source unregistered _)⟩

/-- The engine requests read/write data protection. This cannot take the executable
noexec-mount branch. The supported range and every partial-failure packet depend on the
same address space on both sides of the network step. -/
private theorem networkProtect {s u tid t e sp answers next events}
    (before : StartupCall.Pending s tid t e) (after : StartupCall.Pending u tid t e)
    (mapped : s.external.currentSpace? = some sp) (same : u.external.currentSpace? = some sp)
    (unregistered : NoRseq s) (number : e.context.get .rax &&& 0xffffffff = Mprotect.number)
    (rwData : (Engine.syscallArguments e.context).arg3 = Llama2c.PROT_RW)
    (reply : Engine.step P u (.reply answers) = .next next events) :
    ∃ old es, Engine.step P s (.reply answers) = .next old es := by
  let args := Mprotect.Arguments.decode (Engine.syscallArguments e.context)
  let entry : PendingEntry u tid t e := ⟨after.current,after.found,after.phase,after.filters⟩
  obtain ⟨r,raw,guard⟩ := entry.accepted reply
  rw [number] at raw
  rcases (privconst% ProvableZdr.Gate.TraceProofs.MprotectReply ProvableZdr.Gate.FrameProofs.protect_dispatch)
      (answers := answers) (raw := Engine.syscallArguments e.context) after same with ⟨err,failed⟩ | good
  · rw [failed] at raw
    contradiction
  obtain ⟨ch,packet,supported,executed⟩ := good
  have executable : args.permissions.execute = false := by
    change (protectionPermissions (Engine.syscallArguments e.context).arg3).execute = false
    rw [rwData]; rfl
  have clearPath : (privconst% ProvableZdr.Gate.TraceProofs.MprotectReply ProvableZdr.Gate.FrameProofs.noExecGap)
      s.external sp args = false := by
    change (_ && _ && args.permissions.execute && _) = false
    simp [executable]
  have accepted := (privconst% ProvableZdr.Gate.TraceProofs.MprotectReply ProvableZdr.Gate.FrameProofs.protect_accepts)
    before mapped clearPath supported ch
  rw [← packet] at accepted
  have back := (privconst% ProvableZdr.Gate.TraceProofs.MprotectReply ProvableZdr.Gate.FrameProofs.protect_reply)
    before number rfl ch accepted (Quiet.areasKept_of_source unregistered _)
  have normal := accepted_return_normal entry (number ▸ executed) reply
  have value : (Mprotect.effect s.external t.space sp args ch).value =
      (Mprotect.effect u.external t.space sp args ch).value := by
    cases valid : Mprotect.validate args <;> cases zero : args.length == 0 <;> cases ch <;>
      simp only [Mprotect.effect,valid,zero,↓reduceIte,Bool.false_eq_true,Effect.returning]
  exact ⟨_,_,VM.engine_reply_returns _ _ _ _ _ _ _ _ _ before.current before.found before.phase before.filters
    back.executed rfl (value ▸ normal) back.current back.found back.pending back.quiet back.refresh back.areas⟩

/-- Network commutation at the engine calls selected by `sel`, with the binders of
`NetworkFilePackets`. -/
def NetworkFilesAt (sel : SyscallEntry → Prop) : Prop :=
  ∀ {h s w id event u log tid t entry}, Invariant installed h s w → SourceFacts h s →
    EngineAt s tid → s.external.current = some tid → s.external.task? tid = some t →
    t.phase = .syscall entry → t.signalPending = false → ChildEngineEntry entry → sel entry →
    ((Engine.syscallNumber entry.context).toNat = 8 → (Engine.syscallArguments entry.context).arg1 = 3) →
    (∀ c : FileDescriptorCall, Engine.syscallNumber entry.context = c.number →
      (descriptorId s tid ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat).isSome = true) →
    Engine.step P s (.network id event) = .next u log →
    ∀ answers next events, Engine.step P u (.reply answers) = .next next events →
      ∃ old es, Engine.step P s (.reply answers) = .next old es

/-- File, heap, mapping and exit calls still needed for network commutation. -/
abbrev NetworkRemainingPackets : Prop :=
  NetworkFilesAt fun e => (Engine.syscallNumber e.context).toNat ∈ [0,1,2,3,8,9,12,19,20,231]

theorem networkFilesOfMemory (remaining : NetworkRemainingPackets) : NetworkFilePackets := by
  intro h s w id event u log tid t entry inv src engine selected row phase quiet rule allowed seek occupied step answers next events reply
  let nr := (Engine.syscallNumber entry.context).toNat
  obtain ⟨before,after,sp,mapped,same⟩ := networkVmSites src engine selected row phase quiet step
  by_cases protect : nr = 10
  · have args := rule.args
    change Llama2c.argsOk nr _ = true at args
    rw [protect] at args
    exact networkProtect before after mapped same src.machine.childCalls.rseq
      ((maskedSyscallNumber entry).trans (BitVec.eq_of_toNat_eq protect)) (beq_iff_eq.mp args) reply
  by_cases unmap : nr = 11
  · exact networkUnmap before after mapped same src.machine.childCalls.rseq
      ((maskedSyscallNumber entry).trans (BitVec.eq_of_toNat_eq unmap)) reply
  have rest : nr ∈ [0,1,2,3,8,9,12,19,20,231] := by
    change nr ∈ _ at allowed
    simpa only [List.mem_cons,List.not_mem_nil,or_false,protect,unmap,false_or] using allowed
  exact remaining inv src engine selected row phase quiet rule rest seek occupied step answers next events reply

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
