import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineDataArms
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCpuView
import X86Proofs.Step.Wrapper

namespace ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
open X86 X86.Helpers X86.Machine X86.Runtime X86Proofs
open LinuxUser LinuxUser.Machine LinuxUserProofs
open scoped X86.Runtime.Syntax

variable (tsc : BitVec 64) (pf : Bool)

abbrev profBindings (tsc : BitVec 64) : X86.Machine.Bindings :=
  attemptBindings Machine.Profile.platform tsc

private theorem hook_translate :
    ∀ lin mode, Keeps ((Attempt.translation pf).call lin mode) :=
  keeps_platform_translate pf

private theorem hook_deliver :
    ∀ ev vec err ip, Keeps (Attempt.delivery.call ev vec err ip) :=
  keeps_platform_deliver

private theorem hook_cpuid :
    letI := profBindings tsc
    ∀ leaf subleaf, Keeps ((inferInstance : X86.Get_CPUID_Value.Binding KernelData).call leaf subleaf) := by
  letI := profBindings tsc
  intro leaf subleaf
  change Keeps (do
    match X86.Machine.Cpuid.queryAtState (profBindings tsc).processor.cpuid (← get) leaf.toNat subleaf.toNat with
    | .ok value => pure value
    | .error message => throw (.externalFailure message))
  refine keeps_bind _ _ keeps_get fun st => ?_
  cases X86.Machine.Cpuid.queryAtState (profBindings tsc).processor.cpuid st leaf.toNat subleaf.toNat
  · exact keeps_throw _
  · exact keeps_pure _

private theorem hook_unimpl :
    ∀ msg cont opt, Keeps ((inferInstance : Unimplemented_Feature.Binding KernelData).call msg cont opt) := by
  intro msg cont opt
  change Keeps (if (cont && !opt && ["Logical_Mem_Read(acquire_lock=>True)",
      "Logical_Mem_Write(release_lock=>True)", "LockedMemRead"].contains msg) = true then
    pure () else throw (.externalFailure s!"unimplemented feature: {msg}"))
  split
  · exact keeps_pure ()
  · exact keeps_throw _

private theorem keeps_traceEvent {ε : Type} (ch msg : String) :
    Keeps (X86.Runtime.traceEvent (exception := ε) (σ := KernelState) ch msg) :=
  fun _ _ _ => rfl

private theorem keeps_readPhysicalByte [X86.Machine.MemoryType.Config] {ε : Type} (addr : BitVec 64) :
    Keeps (Bindings.PhysicalAccess.readPhysicalByte (σ := KernelData) (exception := ε) addr) := by
  unfold Bindings.PhysicalAccess.readPhysicalByte
  refine keeps_bind _ _ keeps_get fun state => ?_
  refine keeps_bind _ _ (keeps_liftExceptEmpty _) fun blocked => ?_
  refine keeps_ite _ _ _ (fun _ => keeps_pure _) fun _ => ?_
  cases PhysicalMemory.read state.external addr with
  | some _ => exact keeps_pure _
  | none => exact keeps_throw _

private theorem keeps_writePhysicalByte [X86.Machine.MemoryType.Config] {ε : Type} (addr : BitVec 64) (b : UInt8) :
    Keeps (Bindings.PhysicalAccess.writePhysicalByte (σ := KernelData) (exception := ε) addr b) := by
  intro s _ _
  unfold Bindings.PhysicalAccess.writePhysicalByte
  rw [specM_bind_run _ _ (show (get : SpecM ε KernelState KernelState).run s = (.ok s, s) from rfl)]
  cases Bindings.MemoryType.smrrBlocked s addr with
  | error e => rfl
  | ok blk =>
    cases blk with
    | true => rfl
    | false =>
      cases (PhysicalMemory.read s.external addr).isNone <;> rfl

private theorem keeps_byteCount {ε : Type} (size : Int) :
    Keeps (Bindings.PhysicalAccess.byteCount (σ := KernelData) (exception := ε) size) := by
  intro s _ _
  unfold Bindings.PhysicalAccess.byteCount
  cases (size < 0 || size % 8 != 0) <;> rfl

private theorem keeps_checkTranslation {ε : Type} (physical : Address_Translation) (size : Int) :
    Keeps (Bindings.PhysicalAccess.checkTranslation (σ := KernelData) (exception := ε) physical size) := by
  unfold Bindings.PhysicalAccess.checkTranslation
  refine keeps_bind _ _ (keeps_byteCount size) fun count => ?_
  by_cases h : (physical.is_split_access &&
      (physical.translation1.size_in_bytes ≤ 0 || physical.translation1.size_in_bytes ≥ Int.ofNat count)) = true
  · simp only [h, ↓reduceIte]; exact keeps_throw _
  · simp only [h]; exact keeps_pure ()

private theorem keeps_readBytes [X86.Machine.MemoryType.Config] {ε : Type} (size : Int) (addr : Nat → BitVec 64) :
    Keeps (Bindings.PhysicalAccess.readBytes (σ := KernelData) (exception := ε) size addr) := by
  unfold Bindings.PhysicalAccess.readBytes
  refine keeps_bind _ _ (keeps_byteCount size) fun count => ?_
  refine keeps_bind _ _ (keeps_forIn_range _ _ _ fun i r =>
    keeps_bind _ _ (keeps_readPhysicalByte _) fun _ => keeps_pure _) fun _ => keeps_pure _

private theorem keeps_writeBytes [X86.Machine.MemoryType.Config] {ε : Type} (size : Int) (addr : Nat → BitVec 64) (val : Bits size) :
    Keeps (Bindings.PhysicalAccess.writeBytes (σ := KernelData) (exception := ε) size addr val) := by
  unfold Bindings.PhysicalAccess.writeBytes
  refine keeps_bind _ _ (keeps_byteCount size) fun count => ?_
  refine keeps_bind _ _ (keeps_forIn_range _ _ _ fun i _ =>
    keeps_bind _ _ (keeps_writePhysicalByte _ _) fun _ => keeps_pure _) fun _ => keeps_pure _

private theorem hook_physRead :
    letI := profBindings tsc
    ∀ physical size, Keeps ((inferInstance : Physical_Mem_Read.Binding KernelData).call physical size) := by
  letI := profBindings tsc
  intro physical size
  change Keeps (do
    Bindings.PhysicalAccess.checkTranslation (σ := KernelData) physical size
    let value ← Bindings.PhysicalAccess.readBytes (σ := KernelData) size (Bindings.PhysicalAccess.physicalByteAddress physical)
    X86.Runtime.traceEvent "isa.memory" "load"
    pure value)
  refine keeps_bind _ _ (keeps_checkTranslation physical size) fun _ => ?_
  refine keeps_bind _ _ (keeps_readBytes size _) fun _ => ?_
  exact keeps_bind _ _ (keeps_traceEvent _ _) fun _ => keeps_pure _

private theorem hook_physWrite :
    letI := profBindings tsc
    ∀ physical size val, Keeps ((inferInstance : Physical_Mem_Write.Binding KernelData).call physical size val) := by
  letI := profBindings tsc
  intro physical size val
  change Keeps (do
    Bindings.PhysicalAccess.checkTranslation (σ := KernelData) physical size
    Bindings.PhysicalAccess.writeBytes (σ := KernelData) size (Bindings.PhysicalAccess.physicalByteAddress physical) val
    X86.Runtime.traceEvent "isa.memory" "store")
  refine keeps_bind _ _ (keeps_checkTranslation physical size) fun _ => ?_
  exact keeps_bind _ _ (keeps_writeBytes size _ val) fun _ => keeps_traceEvent _ _

private theorem hook_physFetch :
    letI := profBindings tsc
    ∀ addr size, Keeps ((inferInstance : X86.__Physical_Mem_Fetch.Binding KernelData).call addr size) := by
  letI := profBindings tsc
  intro addr size
  change Keeps (do let b ← Bindings.PhysicalAccess.readPhysicalByte (σ := KernelData) addr; pure b.toBitVec)
  exact keeps_bind _ _ (keeps_readPhysicalByte addr) fun _ => keeps_pure _

private theorem hook_tracePhys :
    ∀ {size} a b c d e, Keeps (@X86.__Trace_Physical_Mem.Binding.call KernelData inferInstance size a b c d e) :=
  fun _ _ _ _ _ => keeps_pure ()

private theorem hook_traceCycle :
    Keeps ((inferInstance : X86.__Trace_Next_Cycle.Binding KernelData).call) :=
  keeps_pure ()

private theorem hook_fuzzWrite :
    ∀ a, Keeps ((inferInstance : X86.__Fuzz_Next_Mem_Write.Binding KernelData).call a) :=
  fun _ => keeps_throw _

private theorem hook_ssRead :
    ∀ a b c d, Keeps ((inferInstance : CET.Shadow_Stack_Read.Binding KernelData).call a b c d) :=
  fun _ _ _ _ => keeps_throw _

private theorem hook_ssWrite :
    ∀ {size_in_bits} a b c d e, Keeps (@CET.Shadow_Stack_Write.Binding.call KernelData inferInstance size_in_bits a b c d e) :=
  fun _ _ _ _ _ => keeps_throw _

macro "engine_hooks " tsc:term:max ppSpace pf:term:max : tactic => `(tactic| (
  first
  | exact hook_translate $pf
  | exact hook_deliver
  | exact hook_cpuid $tsc
  | exact hook_unimpl
  | exact hook_physRead $tsc
  | exact hook_physWrite $tsc
  | exact hook_physFetch $tsc
  | exact hook_tracePhys
  | exact hook_traceCycle
  | exact hook_fuzzWrite
  | exact hook_ssRead
  | exact hook_ssWrite))

end ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
