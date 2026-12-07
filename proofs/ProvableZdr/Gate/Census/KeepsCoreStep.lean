import ProvableZdr.Gate.Census.KeepsCorePlain
import ProvableZdr.Gate.Census.KeepsCoreEscaped
import ProvableZdr.Gate.Proof.Files.GeneratedFrame
import LinuxUserProofs.Generated.Unary
import LinuxUserProofs.Step.Growth
import LinuxUserProofs.VM.StackGrowth
import LinuxUserProofs.VM.LoadImage
import X86Proofs.Step.Wrapper
import ProvableZdr.Gate.CryptoBridge.Sites

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace ProvableZdr.Gate.Proof.Census.KeepsCore.Step

open X86 X86.Runtime X86.Helpers X86.Machine X86Proofs
open LinuxUser LinuxUser.Machine LinuxUserProofs
open ProvableZdr.Gate.Proof.Census.KeepsCore
open scoped X86.Runtime.Syntax

/-! ### Strict eligibility for crypto text sites -/

def plainNonFF (b : UInt8) : Bool :=
  (b ≤ 0x3d && b.toNat % 8 ≤ 5) || (0x50 ≤ b && b ≤ 0x5f) ||
  b == 0x63 || (0x68 ≤ b && b ≤ 0x6b) || (0x70 ≤ b && b ≤ 0x7f) ||
  (0x80 ≤ b && b ≤ 0x85 && b != 0x82) || (0x88 ≤ b && b ≤ 0x8b) ||
  b == 0x8d || b == 0x90 || b == 0xa4 || b == 0xa5 || (0xa8 ≤ b && b ≤ 0xab) ||
  (0xb0 ≤ b && b ≤ 0xbf) || b == 0xc0 || b == 0xc1 || b == 0xc3 ||
  b == 0xc6 || b == 0xc7 || (0xd0 ≤ b && b ≤ 0xd3) ||
  b == 0xe8 || b == 0xe9 || b == 0xeb || b == 0xf6 || b == 0xf7 || b == 0xfe

def isEscapedOp (b : UInt8) : Bool :=
  b == 0x1f || (0x40 ≤ b && b ≤ 0x4f) || (0x80 ≤ b && b ≤ 0x9f) ||
  [0xa4, 0xa5, 0xac, 0xad, 0xaf, 0xb6, 0xb7, 0xbd, 0xbe, 0xbf].contains b ||
  (0xc8 ≤ b && b ≤ 0xcf)

def isScanPrefixB (b : UInt8) : Bool :=
  (0x40 ≤ b && b ≤ 0x4f) || b == 0x66 || b == 0x2e || b == 0xf3 || b == 0x64 ||
  b == 0x65 || b == 0xf0 || b == 0xf2 || b == 0x67 || b == 0x3e

def strictEligible (bytes : List UInt8) : Bool :=
  let pre := bytes.takeWhile isScanPrefixB
  let rest := bytes.dropWhile isScanPrefixB
  bytes.length ≤ 15 &&
  match rest with
  | op :: tail =>
    if plainNonFF op then pre.length < 15
    else if op == 0xff then
      match tail with
      | modrm :: _ => pre.length < 15 && [0, 1, 2, 4, 6].contains (modrm.toNat / 8 % 8)
      | [] => false
    else if op == 0x0f then
      match tail with
      | op2 :: _ => pre.length + 1 < 15 && isEscapedOp op2
      | [] => false
    else false
  | [] => false

private theorem scanPrefix_of_bool (b : UInt8) (h : isScanPrefixB b = true) : ScanPrefix b := by
  have hall : ∀ x : UInt8, isScanPrefixB x = true →
      (x.toBitVec ∈ [0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a, 0x4b,
        0x4c, 0x4d, 0x4e, 0x4f] ∨ x = 0x66 ∨ x = 0x2E ∨ x = 0xF3 ∨ x = 0x64 ∨ x = 0x65 ∨
        x = 0xF0 ∨ x = 0xF2 ∨ x = 0x67 ∨ x = 0x3E) := by decide +kernel
  exact hall b h

private theorem legacyOpcode_of_plainNonFF (b : UInt8) (h : plainNonFF b = true) :
    LegacyOpcode b.toBitVec := by
  have hall : ∀ x : UInt8, plainNonFF x = true →
      ((BitVec.and x.toBitVec 240#8 == 64#8) = false ∧
       ∀ p ∈ ([0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65, 0x66, 0x67, 0xF0, 0xF2, 0xF3,
               0x62, 0xC4, 0xC5, 0xD5, 0x0F] : List (BitVec 8)), (x.toBitVec == p) = false) := by
    decide +kernel
  exact hall b h

private theorem legacyOpcode_ff : LegacyOpcode (0xff : UInt8).toBitVec := by
  refine ⟨by decide, fun p hp => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem escaped_ne_38_3a (b : UInt8) (h : isEscapedOp b = true) :
    b ≠ 0x38 ∧ b ≠ 0x3A := by
  have hall : ∀ x : UInt8, isEscapedOp x = true → x ≠ 0x38 ∧ x ≠ 0x3A := by decide +kernel
  exact hall b h

/-! ### Profile hook laws for `KernelData` -/

section ProfileHooks

variable (tsc : BitVec 64) (pf : Bool)

private abbrev profBindings (tsc : BitVec 64) : X86.Machine.Bindings :=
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
  fun _ _ => rfl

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
  intro s _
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
  intro s _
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

local macro "discharge_hooks" : tactic => `(tactic| (
  first
  | exact hook_translate pf
  | exact hook_deliver
  | exact hook_cpuid tsc
  | exact hook_unimpl
  | exact hook_physRead tsc
  | exact hook_physWrite tsc
  | exact hook_physFetch tsc
  | exact hook_tracePhys
  | exact hook_traceCycle
  | exact hook_fuzzWrite
  | exact hook_ssRead
  | exact hook_ssWrite))

local macro "decode_arm" opFn:ident thm:ident hcore:ident hgd:ident hrun:ident ip:ident ctx:ident u:ident r:ident t:ident : tactic => `(tactic| (
  have hkd : Keeps ($opFn (σ := KernelData) $ip $ctx) := by apply $thm <;> discharge_hooks
  have h1 := hkd $u (dr7_gd_of_coreView $hcore $hgd)
  change some (($opFn (σ := KernelData) $ip $ctx).run $u) = some ($r, $t) at $hrun:ident
  have ht := (congrArg Prod.snd (Option.some.inj $hrun)).symm
  exact (ht ▸ h1).trans $hcore))

local macro "decode_arm3" opFn:ident thm:ident opLit:num hcore:ident hgd:ident hrun:ident ip:ident ctx:ident u:ident r:ident t:ident : tactic => `(tactic| (
  have hkd : Keeps ($opFn (σ := KernelData) $ip $ctx ($opLit : UInt8).toBitVec) := by apply $thm <;> discharge_hooks
  have h1 := hkd $u (dr7_gd_of_coreView $hcore $hgd)
  change some (($opFn (σ := KernelData) $ip $ctx ($opLit : UInt8).toBitVec).run $u) = some ($r, $t) at $hrun:ident
  have ht := (congrArg Prod.snd (Option.some.inj $hrun)).symm
  exact (ht ▸ h1).trans $hcore))

private theorem decode0_plainNonFF (ip : BitVec 64) (ctx : Instruction_Context)
    (op : UInt8) (hop : plainNonFF op = true)
    (s u t : KernelState) (r : Except (Error X86.Exception) Unit)
    (hgd : s.DR7.GD = 0) (hrex2 : ctx.rex2_prefix_present = false)
    (hcore : coreView u = coreView s) (hmode : In64BitMode u) :
    letI : X86.Machine.Bindings := profBindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    (Mem_Fetch ip 8).run s = (.ok op.toBitVec, u) →
    (Decode_Legacy_0 ip ctx).run s = some (r, t) →
    coreView t = coreView s := by
  letI : X86.Machine.Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  intro hfetch hrun
  unfold Decode_Legacy_0 at hrun
  rw [ite_eq_right (fun h => Bool.false_ne_true (hrex2.symm.trans h))] at hrun
  rw [partialSpecM_liftTotal_bind_run _ _ hfetch] at hrun
  rw [partialSpecM_liftTotal_bind_run _ _ hmode] at hrun
  have hmem : op ∈ [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x28, 0x29, 0x2a, 0x2b, 0x2c, 0x2d, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x38, 0x39, 0x3a, 0x3b, 0x3c, 0x3d, 0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59, 0x5a, 0x5b, 0x5c, 0x5d, 0x5e, 0x5f, 0x63, 0x68, 0x69, 0x6a, 0x6b, 0x70, 0x71, 0x72, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78, 0x79, 0x7a, 0x7b, 0x7c, 0x7d, 0x7e, 0x7f, 0x80, 0x81, 0x83, 0x84, 0x85, 0x88, 0x89, 0x8a, 0x8b, 0x8d, 0x90, 0xa4, 0xa5, 0xa8, 0xa9, 0xaa, 0xab, 0xb0, 0xb1, 0xb2, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7, 0xb8, 0xb9, 0xba, 0xbb, 0xbc, 0xbd, 0xbe, 0xbf, 0xc0, 0xc1, 0xc3, 0xc6, 0xc7, 0xd0, 0xd1, 0xd2, 0xd3, 0xe8, 0xe9, 0xeb, 0xf6, 0xf7, 0xfe] := by
    have : ∀ x : UInt8, plainNonFF x = true → x ∈ [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x28, 0x29, 0x2a, 0x2b, 0x2c, 0x2d, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x38, 0x39, 0x3a, 0x3b, 0x3c, 0x3d, 0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59, 0x5a, 0x5b, 0x5c, 0x5d, 0x5e, 0x5f, 0x63, 0x68, 0x69, 0x6a, 0x6b, 0x70, 0x71, 0x72, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78, 0x79, 0x7a, 0x7b, 0x7c, 0x7d, 0x7e, 0x7f, 0x80, 0x81, 0x83, 0x84, 0x85, 0x88, 0x89, 0x8a, 0x8b, 0x8d, 0x90, 0xa4, 0xa5, 0xa8, 0xa9, 0xaa, 0xab, 0xb0, 0xb1, 0xb2, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7, 0xb8, 0xb9, 0xba, 0xbb, 0xbc, 0xbd, 0xbe, 0xbf, 0xc0, 0xc1, 0xc3, 0xc6, 0xc7, 0xd0, 0xd1, 0xd2, 0xd3, 0xe8, 0xe9, 0xeb, 0xf6, 0xf7, 0xfe] := by decide +kernel
    exact this op hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_00 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_00 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_01 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_01 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_02 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_02 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_03 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_03 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_04 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_04 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_05 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_05 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_08 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_08 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_09 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_09 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_0A ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_0A hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_0B ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_0B hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_0C ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_0C hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_0D ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_0D hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_10 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_10 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_11 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_11 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_12 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_12 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_13 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_13 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_14 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_14 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_15 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_15 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_18 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_18 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_19 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_19 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_1A ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_1A hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_1B ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_1B hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_1C ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_1C hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_1D ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_1D hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_20 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_20 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_21 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_21 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_22 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_22 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_23 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_23 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_24 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_24 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_25 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_25 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_28 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_28 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_29 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_29 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_2A ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_2A hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_2B ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_2B hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_2C ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_2C hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_2D ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_2D hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_30 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_30 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_31 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_31 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_32 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_32 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_33 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_33 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_34 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_34 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_35 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_35 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_38 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_38 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_39 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_39 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_3A ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_3A hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_3B ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_3B hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_3C ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_3C hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_3D ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_3D hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_50 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_50 0x50 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_51 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_51 0x51 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_52 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_52 0x52 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_53 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_53 0x53 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_54 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_54 0x54 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_55 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_55 0x55 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_56 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_56 0x56 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_57 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_57 0x57 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_58 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_58 0x58 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_59 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_59 0x59 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_5A ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_5A 0x5a hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_5B ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_5B 0x5b hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_5C ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_5C 0x5c hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_5D ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_5D 0x5d hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_5E ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_5E 0x5e hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_5F ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_5F 0x5f hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_63 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_63 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_68 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_68 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_69 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_69 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_6A ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_6A hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_6B ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_6B hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_70 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_70 0x70 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_71 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_71 0x71 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_72 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_72 0x72 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_73 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_73 0x73 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_74 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_74 0x74 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_75 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_75 0x75 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_76 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_76 0x76 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_77 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_77 0x77 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_78 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_78 0x78 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_79 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_79 0x79 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_7A ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_7A 0x7a hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_7B ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_7B 0x7b hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_7C ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_7C 0x7c hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_7D ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_7D 0x7d hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_7E ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_7E 0x7e hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_7F ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_7F 0x7f hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_80 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_80 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_81 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_81 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_83 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_83 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_84 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_84 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_85 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_85 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_88 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_88 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_89 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_89 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_8A ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_8A hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_8B ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_8B hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_8D ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_8D hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_90 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_90 0x90 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_A4 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_A4 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_A5 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_A5 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_A8 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_A8 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_A9 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_A9 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_AA ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_AA hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_AB ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_AB hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_B0 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_B0 0xb0 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_B1 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_B1 0xb1 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_B2 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_B2 0xb2 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_B3 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_B3 0xb3 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_B4 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_B4 0xb4 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_B5 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_B5 0xb5 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_B6 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_B6 0xb6 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_B7 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_B7 0xb7 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_B8 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_B8 0xb8 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_B9 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_B9 0xb9 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_BA ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_BA 0xba hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_BB ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_BB 0xbb hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_BC ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_BC 0xbc hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_BD ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_BD 0xbd hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_BE ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_BE 0xbe hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_0_Opcode_BF ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_BF 0xbf hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_C0 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_C0 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_C1 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_C1 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_C3 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_C3 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_C6 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_C6 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_C7 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_C7 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_D0 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_D0 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_D1 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_D1 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_D2 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_D2 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_D3 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_D3 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_E8 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_E8 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_E9 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_E9 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_EB ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_EB hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_F6 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_F6 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_F7 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_F7 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_0_Opcode_FE ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_0_Opcode_FE hcore hgd hrun ip ctx u r t

private def selectFF_not_farB (lock : Bool) (x : UInt8) : Bool :=
  match Select_Legacy_0_Opcode_FF { (default : Instruction_Context) with lock_prefix_present := lock } true x.toBitVec with
  | .ok idx => idx != 5 && idx != 6
  | .error _ => true

private theorem selectFF_not_far (ctx : Instruction_Context) (modrm : UInt8)
    (hgrp : [0, 1, 2, 4, 6].contains (modrm.toNat / 8 % 8) = true) :
    ∀ idx, Select_Legacy_0_Opcode_FF ctx true modrm.toBitVec = .ok idx → idx ≠ 5 ∧ idx ≠ 6 := by
  have heq : Select_Legacy_0_Opcode_FF ctx true modrm.toBitVec =
      Select_Legacy_0_Opcode_FF { (default : Instruction_Context) with lock_prefix_present := ctx.lock_prefix_present } true modrm.toBitVec := rfl
  have hall : ∀ (lock : Bool) (x : UInt8), [0, 1, 2, 4, 6].contains (x.toNat / 8 % 8) = true →
      selectFF_not_farB lock x = true := by decide +kernel
  intro idx hsel
  rw [heq] at hsel
  have h := hall ctx.lock_prefix_present modrm hgrp
  unfold selectFF_not_farB at h
  rw [hsel] at h
  simpa [Bool.and_eq_true] using h

private theorem keeps_ff_tail (tsc : BitVec 64) (pf : Bool) (modrm : UInt8) :
    letI : X86.Machine.Bindings := profBindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    Keeps (do
      if (modrm.toBitVec[7:6] == 0b11 and modrm.toBitVec[5:3] == 0b011 and (← In_64Bit_Mode)) then
        liftM (Report_Invalid_Opcode)
      if (modrm.toBitVec[7:6] == 0b11 and modrm.toBitVec[5:3] == 0b101 and (← In_64Bit_Mode)) then
        liftM (Report_Invalid_Opcode)
      if (modrm.toBitVec[5:3] == 0b111 and (← In_64Bit_Mode)) then
        liftM (Report_Invalid_Opcode)
      Unimplemented_Feature "unselected instruction form" false true : SpecM X86.Exception KernelState Unit) := by
  letI : X86.Machine.Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  have h64 : Keeps (In_64Bit_Mode (σ := KernelData)) :=
    ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.In_64Bit_Mode
  have hinv : Keeps (liftM (Report_Invalid_Opcode) : SpecM X86.Exception KernelState Unit) :=
    fun s _ => rfl
  have hun : Keeps (Unimplemented_Feature (σ := KernelData) "unselected instruction form" false true) := by
    unfold Unimplemented_Feature; exact keeps_liftNoSource _ (hook_unimpl _ _ _)
  have hstep3 : Keeps (do
      if (modrm.toBitVec[5:3] == 0b111 and (← In_64Bit_Mode)) then liftM (Report_Invalid_Opcode)
      Unimplemented_Feature "unselected instruction form" false true : SpecM X86.Exception KernelState Unit) :=
    keeps_bind _ _ h64 fun _ => keeps_ite _ _ _ (fun _ => keeps_bind _ _ hinv fun _ => hun) (fun _ => hun)
  have hstep2 : Keeps (do
      if (modrm.toBitVec[7:6] == 0b11 and modrm.toBitVec[5:3] == 0b101 and (← In_64Bit_Mode)) then
        liftM (Report_Invalid_Opcode)
      if (modrm.toBitVec[5:3] == 0b111 and (← In_64Bit_Mode)) then liftM (Report_Invalid_Opcode)
      Unimplemented_Feature "unselected instruction form" false true : SpecM X86.Exception KernelState Unit) :=
    keeps_bind _ _ h64 fun _ => keeps_ite _ _ _ (fun _ => keeps_bind _ _ hinv fun _ => hstep3) (fun _ => hstep3)
  exact keeps_bind _ _ h64 fun _ => keeps_ite _ _ _ (fun _ => keeps_bind _ _ hinv fun _ => hstep2) (fun _ => hstep2)

private theorem decode0_ff (ip : BitVec 64) (ctx : Instruction_Context)
    (modrm : UInt8) (hgrp : [0, 1, 2, 4, 6].contains (modrm.toNat / 8 % 8) = true)
    (s u u' t : KernelState) (r : Except (Error X86.Exception) Unit)
    (hgd : s.DR7.GD = 0) (hrex2 : ctx.rex2_prefix_present = false)
    (hcore : coreView u = coreView s) (hcore' : coreView u' = coreView u)
    (hmode : In64BitMode u) (hmode' : In64BitMode u') :
    letI : X86.Machine.Bindings := profBindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    (Mem_Fetch ip 8).run s = (.ok (0xff : UInt8).toBitVec, u) →
    (Mem_Fetch (BitVec.add ip 1#64) 8).run u = (.ok modrm.toBitVec, u') →
    (Decode_Legacy_0 ip ctx).run s = some (r, t) →
    coreView t = coreView s := by
  letI : X86.Machine.Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  intro hfetch hfetchM hrun
  unfold Decode_Legacy_0 at hrun
  rw [ite_eq_right (fun h => Bool.false_ne_true (hrex2.symm.trans h))] at hrun
  rw [partialSpecM_liftTotal_bind_run _ _ hfetch] at hrun
  rw [partialSpecM_liftTotal_bind_run _ _ hmode] at hrun
  change some ((Decode_Legacy_0_Opcode_FF ip ctx).run u) = some (r, t) at hrun
  have ht : t = ((Decode_Legacy_0_Opcode_FF ip ctx).run u).2 := (congrArg Prod.snd (Option.some.inj hrun)).symm
  rw [ht]
  unfold Decode_Legacy_0_Opcode_FF
  rw [specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (value := BitVec.add ip 1#64) rfl]
  rw [specM_bind_run _ _ hfetchM]
  rw [specM_bind_run _ _ hmode']
  have hgd' : u'.DR7.GD = 0 := dr7_gd_of_coreView (hcore'.trans hcore) hgd
  cases hsel : Select_Legacy_0_Opcode_FF ctx true modrm.toBitVec with
  | error e =>
    exact hcore'.trans hcore
  | ok idx =>
    have ⟨hne5, hne6⟩ := selectFF_not_far ctx modrm hgrp idx hsel
    have hselL : (liftM (Except.ok idx : Except (Error Empty) Int) :
        SpecM X86.Exception KernelState Int).run u' = (.ok idx, u') := rfl
    rw [specM_bind_run _ _ hselL]
    have h5 : (idx == 5) = false := beq_false_of_ne hne5
    have h6 : (idx == 6) = false := beq_false_of_ne hne6
    rw [h5, h6]
    simp only [Bool.false_eq_true, ite_false]
    have hkeep : Keeps (
      if (idx == 1) = true then do
        Instructions.PUSH_GPRv_FFr6 (← Std.Bits.Add_int (n := 64) ip 2) ctx modrm.toBitVec[2:0]
        pure ()
      else if (idx == 2) = true then do
        Instructions.PUSH_MEMv (← Std.Bits.Add_int (n := 64) ip 2) ctx modrm.toBitVec[7:6] modrm.toBitVec[2:0]
        pure ()
      else if (idx == 3) = true then do
        Instructions.CALL_NEAR_GPRv (← Std.Bits.Add_int (n := 64) ip 2) ctx modrm.toBitVec[2:0]
        pure ()
      else if (idx == 4) = true then do
        Instructions.CALL_NEAR_MEMv (← Std.Bits.Add_int (n := 64) ip 2) ctx modrm.toBitVec[7:6] modrm.toBitVec[2:0]
        pure ()
      else if (idx == 7) = true then do
        Instructions.JMP_GPRv (← Std.Bits.Add_int (n := 64) ip 2) ctx modrm.toBitVec[2:0]
        pure ()
      else if (idx == 8) = true then do
        Instructions.JMP_MEMv (← Std.Bits.Add_int (n := 64) ip 2) ctx modrm.toBitVec[7:6] modrm.toBitVec[2:0]
        pure ()
      else if (idx == 9) = true then do
        Instructions.DEC_GPRv_FFr1 (← Std.Bits.Add_int (n := 64) ip 2) ctx modrm.toBitVec[2:0]
        pure ()
      else if (idx == 10) = true then do
        Instructions.DEC_MEMv (← Std.Bits.Add_int (n := 64) ip 2) ctx modrm.toBitVec[7:6] modrm.toBitVec[2:0]
        pure ()
      else if (idx == 11) = true then do
        Instructions.DEC_LOCK_MEMv (← Std.Bits.Add_int (n := 64) ip 2) ctx modrm.toBitVec[7:6] modrm.toBitVec[2:0]
        pure ()
      else if (idx == 12) = true then do
        Instructions.INC_GPRv_FFr0 (← Std.Bits.Add_int (n := 64) ip 2) ctx modrm.toBitVec[2:0]
        pure ()
      else if (idx == 13) = true then do
        Instructions.INC_MEMv (← Std.Bits.Add_int (n := 64) ip 2) ctx modrm.toBitVec[7:6] modrm.toBitVec[2:0]
        pure ()
      else if (idx == 14) = true then do
        Instructions.INC_LOCK_MEMv (← Std.Bits.Add_int (n := 64) ip 2) ctx modrm.toBitVec[7:6] modrm.toBitVec[2:0]
        pure ()
      else do
        if (modrm.toBitVec[7:6] == 0b11 and modrm.toBitVec[5:3] == 0b011 and (← In_64Bit_Mode)) then
          liftM (Report_Invalid_Opcode)
        if (modrm.toBitVec[7:6] == 0b11 and modrm.toBitVec[5:3] == 0b101 and (← In_64Bit_Mode)) then
          liftM (Report_Invalid_Opcode)
        if (modrm.toBitVec[5:3] == 0b111 and (← In_64Bit_Mode)) then
          liftM (Report_Invalid_Opcode)
        Unimplemented_Feature "unselected instruction form" false true : SpecM X86.Exception KernelState Unit) := by
      refine keeps_ite _ _ _ (fun _ => keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ => keeps_bind _ _ ?_ fun _ => keeps_pure ()) fun _ => ?_
      · apply ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Instructions.PUSH_GPRv_FFr6 <;> discharge_hooks
      refine keeps_ite _ _ _ (fun _ => keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ => keeps_bind _ _ ?_ fun _ => keeps_pure ()) fun _ => ?_
      · apply ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Instructions.PUSH_MEMv <;> discharge_hooks
      refine keeps_ite _ _ _ (fun _ => keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ => keeps_bind _ _ ?_ fun _ => keeps_pure ()) fun _ => ?_
      · apply ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Instructions.CALL_NEAR_GPRv <;> discharge_hooks
      refine keeps_ite _ _ _ (fun _ => keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ => keeps_bind _ _ ?_ fun _ => keeps_pure ()) fun _ => ?_
      · apply ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Instructions.CALL_NEAR_MEMv <;> discharge_hooks
      refine keeps_ite _ _ _ (fun _ => keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ => keeps_bind _ _ ?_ fun _ => keeps_pure ()) fun _ => ?_
      · apply ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Instructions.JMP_GPRv <;> discharge_hooks
      refine keeps_ite _ _ _ (fun _ => keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ => keeps_bind _ _ ?_ fun _ => keeps_pure ()) fun _ => ?_
      · apply ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Instructions.JMP_MEMv <;> discharge_hooks
      refine keeps_ite _ _ _ (fun _ => keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ => keeps_bind _ _ ?_ fun _ => keeps_pure ()) fun _ => ?_
      · apply ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Instructions.DEC_GPRv_FFr1 <;> discharge_hooks
      refine keeps_ite _ _ _ (fun _ => keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ => keeps_bind _ _ ?_ fun _ => keeps_pure ()) fun _ => ?_
      · apply ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Instructions.DEC_MEMv <;> discharge_hooks
      refine keeps_ite _ _ _ (fun _ => keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ => keeps_bind _ _ ?_ fun _ => keeps_pure ()) fun _ => ?_
      · apply ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Instructions.DEC_LOCK_MEMv <;> discharge_hooks
      refine keeps_ite _ _ _ (fun _ => keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ => keeps_bind _ _ ?_ fun _ => keeps_pure ()) fun _ => ?_
      · apply ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Instructions.INC_GPRv_FFr0 <;> discharge_hooks
      refine keeps_ite _ _ _ (fun _ => keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ => keeps_bind _ _ ?_ fun _ => keeps_pure ()) fun _ => ?_
      · apply ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Instructions.INC_MEMv <;> discharge_hooks
      refine keeps_ite _ _ _ (fun _ => keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ => keeps_bind _ _ ?_ fun _ => keeps_pure ()) fun _ => ?_
      · apply ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Instructions.INC_LOCK_MEMv <;> discharge_hooks
      exact keeps_ff_tail tsc pf modrm
    exact (hkeep u' hgd').trans (hcore'.trans hcore)

private theorem decode1_escaped (ip : BitVec 64) (ctx : Instruction_Context)
    (op2 : UInt8) (hop : isEscapedOp op2 = true)
    (s u t : KernelState) (r : Except (Error X86.Exception) Unit)
    (hgd : s.DR7.GD = 0) (hrex2 : ctx.rex2_prefix_present = false)
    (hcore : coreView u = coreView s) (hmode : In64BitMode u) :
    letI : X86.Machine.Bindings := profBindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    (Mem_Fetch ip 8).run s = (.ok op2.toBitVec, u) →
    (Decode_Legacy_1 ip ctx).run s = some (r, t) →
    coreView t = coreView s := by
  letI : X86.Machine.Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  intro hfetch hrun
  unfold Decode_Legacy_1 at hrun
  rw [ite_eq_right (fun h => Bool.false_ne_true (hrex2.symm.trans h))] at hrun
  rw [partialSpecM_liftTotal_bind_run _ _ hfetch] at hrun
  rw [partialSpecM_liftTotal_bind_run _ _ hmode] at hrun
  have hmem : op2 ∈ [0x1f, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a, 0x4b, 0x4c, 0x4d, 0x4e, 0x4f, 0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8a, 0x8b, 0x8c, 0x8d, 0x8e, 0x8f, 0x90, 0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97, 0x98, 0x99, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f, 0xa4, 0xa5, 0xac, 0xad, 0xaf, 0xb6, 0xb7, 0xbd, 0xbe, 0xbf, 0xc8, 0xc9, 0xca, 0xcb, 0xcc, 0xcd, 0xce, 0xcf] := by
    have : ∀ x : UInt8, isEscapedOp x = true → x ∈ [0x1f, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a, 0x4b, 0x4c, 0x4d, 0x4e, 0x4f, 0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8a, 0x8b, 0x8c, 0x8d, 0x8e, 0x8f, 0x90, 0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97, 0x98, 0x99, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f, 0xa4, 0xa5, 0xac, 0xad, 0xaf, 0xb6, 0xb7, 0xbd, 0xbe, 0xbf, 0xc8, 0xc9, 0xca, 0xcb, 0xcc, 0xcd, 0xce, 0xcf] := by decide +kernel
    exact this op2 hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decode_arm X86.Helpers.Decode_Legacy_1_Opcode_1F ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_1F hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_40 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_40 0x40 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_41 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_41 0x41 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_42 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_42 0x42 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_43 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_43 0x43 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_44 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_44 0x44 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_45 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_45 0x45 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_46 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_46 0x46 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_47 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_47 0x47 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_48 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_48 0x48 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_49 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_49 0x49 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_4A ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_4A 0x4a hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_4B ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_4B 0x4b hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_4C ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_4C 0x4c hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_4D ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_4D 0x4d hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_4E ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_4E 0x4e hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_4F ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_4F 0x4f hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_80 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_80 0x80 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_81 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_81 0x81 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_82 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_82 0x82 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_83 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_83 0x83 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_84 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_84 0x84 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_85 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_85 0x85 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_86 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_86 0x86 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_87 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_87 0x87 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_88 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_88 0x88 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_89 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_89 0x89 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_8A ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_8A 0x8a hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_8B ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_8B 0x8b hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_8C ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_8C 0x8c hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_8D ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_8D 0x8d hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_8E ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_8E 0x8e hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_8F ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_8F 0x8f hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_90 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_90 0x90 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_91 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_91 0x91 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_92 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_92 0x92 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_93 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_93 0x93 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_94 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_94 0x94 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_95 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_95 0x95 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_96 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_96 0x96 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_97 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_97 0x97 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_98 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_98 0x98 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_99 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_99 0x99 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_9A ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_9A 0x9a hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_9B ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_9B 0x9b hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_9C ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_9C 0x9c hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_9D ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_9D 0x9d hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_9E ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_9E 0x9e hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_9F ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_9F 0x9f hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_1_Opcode_A4 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_A4 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_1_Opcode_A5 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_A5 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_1_Opcode_AC ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_AC hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_1_Opcode_AD ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_AD hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_1_Opcode_AF ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_AF hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_1_Opcode_B6 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_B6 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_1_Opcode_B7 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_B7 hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_1_Opcode_BD ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_BD hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_1_Opcode_BE ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_BE hcore hgd hrun ip ctx u r t
  · decode_arm X86.Helpers.Decode_Legacy_1_Opcode_BF ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_BF hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_C8 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_C8 0xc8 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_C9 ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_C9 0xc9 hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_CA ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_CA 0xca hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_CB ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_CB 0xcb hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_CC ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_CC 0xcc hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_CD ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_CD 0xcd hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_CE ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_CE 0xce hcore hgd hrun ip ctx u r t
  · decode_arm3 X86.Helpers.Decode_Legacy_1_Opcode_CF ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Decode_Legacy_1_Opcode_CF 0xcf hcore hgd hrun ip ctx u r t

/-! ### Step-level `CoreView` preservation for `strictEligible` instructions -/

private theorem handleAsync_noEvent {s : KernelState} (he : s.Current_Event = .No_Event) :
    letI : X86.Machine.Bindings := profBindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    Handle_Asynchronous_Event.run s =
      (.ok false, { s with
        Current_Event := .No_Event
        Event_Blocked := { s.Event_Blocked with STI_BLOCKING := false } }) := by
  letI : X86.Machine.Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  unfold Handle_Asynchronous_Event
  rw [accelerated_eq_self]
  simp only [Handle_Asynchronous_Event.source, X86.RFLAGS.IF, X86.Event_Blocked.setSTI_BLOCKING]
  simp [get, getThe, liftM, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
    ExceptT.bindCont, MonadStateOf.get, monadLift, MonadLift.monadLift, pure, ExceptT.pure,
    StateT.pure, StateT.get, ExceptT.lift, Functor.map, StateT.map, Bind.bind, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, he, x86_runtime, HOr.hOr, OrOp.or, strictOr,
    HAnd.hAnd, AndOp.and, strictAnd]

private theorem dr7_gd_of_userModeReady {s : KernelState}
    (hr : LinuxUserProofs.Platform.Translation.UserModeReady s) : s.DR7.GD = 0 := by
  have hc : s.DR7 = LinuxUser.Machine.Profile.processorSeed.DR7 := hr.control
  rw [hc]; decide

private theorem cr4_virt_of_userModeReady {s : KernelState}
    (hr : LinuxUserProofs.Platform.Translation.UserModeReady s) :
    Prelude.CR4.VirtualInterruptsDisabled s.CR4 := by
  rw [hr.cr4]; exact ⟨by decide, by decide⟩

private theorem dr7_bpDisabled_of_userModeReady {s : KernelState}
    (hr : LinuxUserProofs.Platform.Translation.UserModeReady s) :
    Prelude.DR7.BreakpointsDisabled s.DR7 := by
  have hc : s.DR7 = LinuxUser.Machine.Profile.processorSeed.DR7 := hr.control
  rw [hc]; exact ⟨by decide⟩

private def AlwaysThrows {α : Type} (m : SpecM X86.Exception KernelState α) : Prop :=
  ∀ s a t, m.run s ≠ (.ok a, t)

private theorem alwaysThrows_bind_left {α β : Type}
    (m : SpecM X86.Exception KernelState α) (f : α → SpecM X86.Exception KernelState β)
    (hm : AlwaysThrows m) : AlwaysThrows (m >>= f) := by
  intro s b t h
  cases hm' : m.run s with
  | mk rm sm =>
    cases rm with
    | error e => rw [specM_bind_run_error _ _ hm'] at h; cases h
    | ok a => exact hm s a sm hm'

private theorem alwaysThrows_bind_right {α β : Type}
    (m : SpecM X86.Exception KernelState α) (f : α → SpecM X86.Exception KernelState β)
    (hf : ∀ a, AlwaysThrows (f a)) : AlwaysThrows (m >>= f) := by
  intro s b t h
  cases hm' : m.run s with
  | mk rm sm =>
    cases rm with
    | error e => rw [specM_bind_run_error _ _ hm'] at h; cases h
    | ok a => rw [specM_bind_run _ _ hm'] at h; exact hf a sm b t h

private theorem alwaysThrows_ite {α : Type} (c : Bool) (t e : SpecM X86.Exception KernelState α)
    (ht : c = true → AlwaysThrows t) (he : c = false → AlwaysThrows e) :
    AlwaysThrows (if c = true then t else e) := by
  cases hc : c with
  | true => exact ht hc
  | false => exact he hc

private theorem checkDebugTraps_ok_keeps {s t : KernelState} (branch : Bool)
    (hr : LinuxUserProofs.Platform.Translation.UserModeReady s) :
    letI : X86.Machine.Bindings := profBindings tsc
    (Check_Debug_Traps branch).run s = (.ok (), t) →
    coreView t = coreView s ∧ t.RIP = s.RIP ∧ t.external = s.external := by
  letI : X86.Machine.Bindings := profBindings tsc
  intro hrun
  have hcs := LinuxUserProofs.flatCode64_of_validSegments _ hr.valid
  have hb := getInstructionBreakpointMatch_run s hcs hr.lma (dr7_bpDisabled_of_userModeReady hr)
  unfold Check_Debug_Traps at hrun
  rw [accelerated_eq_self] at hrun
  unfold Check_Debug_Traps.source at hrun
  have hg : ∀ st : KernelState, (get : SpecM X86.Exception KernelState KernelState).run st = (.ok st, st) := fun _ => rfl
  have hz : (Std.Bits.Zero 4 : SpecM X86.Exception KernelState (BitVec 4)).run s = (.ok 0, s) := rfl
  have hr_rf : X86.RFLAGS.RF.run s = (.ok (BitVec.extractLsb' 16 1 s.RFLAGS), s) := rfl
  have hr_tf : X86.RFLAGS.TF.run s = (.ok (BitVec.extractLsb' 8 1 s.RFLAGS), s) := rfl
  have hr_btf : X86.IA32_DEBUGCTL.BTF.run s = (.ok (BitVec.extractLsb' 1 1 s.IA32_DEBUGCTL), s) := rfl
  have htail (h : (do
      if ((← X86.RFLAGS.TF) == 0b1 and ((← X86.IA32_DEBUGCTL.BTF) == 0b0 or branch)) then
        modify ({ · with Debug_Single_Step_Trap_Detected := true }) :
      SpecM X86.Exception KernelState Unit).run s = (.ok (), t)) :
      coreView t = coreView s ∧ t.RIP = s.RIP ∧ t.external = s.external := by
    rw [specM_bind_run _ _ hr_tf, specM_bind_run _ _ hr_btf] at h
    split at h
    · have ht : t = { s with Debug_Single_Step_Trap_Detected := true } := (Prod.mk.inj h).2.symm
      subst ht; exact ⟨rfl, rfl, rfl⟩
    · have ht : t = s := (Prod.mk.inj h).2.symm
      subst ht; exact ⟨rfl, rfl, rfl⟩
  have hcont (h : (do
      if ((← get).Debug_Single_Step_Trap_Detected or (← get).Debug_Task_Switch_Trap_Detected or
          (← get).Debug_Breakpoint_Trap_Detected or (← get).Debug_Bus_Lock_Trap_Detected) then
        if (← get).Debug_Single_Step_Trap_Detected then DR6.setBS 0b1
        if (← get).Debug_Task_Switch_Trap_Detected then DR6.setBT 0b1
        if (← get).Debug_Bus_Lock_Trap_Detected then DR6.setBLD 0b0
        DR6.setB ((← get).Debug_Breakpoints_Matched or (0 : Bits 4))
        Clear_Debug_Traps
        IA32_DEBUGCTL.setBTF 0b0
        if (← CPUID_PTTT) then
          Unimplemented_Feature "DR Match Trigger Inputs" false true
        else
          modify ({ · with Execution_Debug_Cause := Debug_Cause.Debug_Trap })
          liftM (Report_Debug_Exception)
      if false then
        DR6.setB (0 : Bits 4)
        Clear_Debug_Traps
        IA32_DEBUGCTL.setBTF 0b0
        modify ({ · with Execution_Debug_Cause := Debug_Cause.Debug_Instruction_Breakpoint })
        liftM (Report_Debug_Exception)
      if ((← X86.RFLAGS.TF) == 0b1 and ((← X86.IA32_DEBUGCTL.BTF) == 0b0 or branch)) then
        modify ({ · with Debug_Single_Step_Trap_Detected := true }) :
      SpecM X86.Exception KernelState Unit).run s = (.ok (), t)) :
      coreView t = coreView s ∧ t.RIP = s.RIP ∧ t.external = s.external := by
    rw [specM_bind_run _ _ (hg s), specM_bind_run _ _ (hg s),
        specM_bind_run _ _ (hg s), specM_bind_run _ _ (hg s)] at h
    by_cases htrap : (s.Debug_Single_Step_Trap_Detected or s.Debug_Task_Switch_Trap_Detected or
        s.Debug_Breakpoint_Trap_Detected or s.Debug_Bus_Lock_Trap_Detected) = true
    · simp only [htrap, ↓reduceIte] at h
      exfalso
      have h_end : ∀ k : Unit → SpecM X86.Exception KernelState Unit,
          AlwaysThrows (do
            let __do_lift ← CPUID_PTTT
            if __do_lift = true then do
              let __r ← Unimplemented_Feature "DR Match Trigger Inputs" false true
              k __r
            else do
              modify ({ · with Execution_Debug_Cause := Debug_Cause.Debug_Trap })
              let __r ← liftM Report_Debug_Exception
              k __r) := fun k =>
        alwaysThrows_bind_right _ _ fun b =>
          alwaysThrows_ite b _ _
            (fun _ => alwaysThrows_bind_left _ _ (fun st a t' h' => by cases h'))
            (fun _ => alwaysThrows_bind_right _ _ fun _ =>
              alwaysThrows_bind_left _ _ (fun st a t' h' => by cases h'))
      have h_b : ∀ k : Unit → SpecM X86.Exception KernelState Unit,
          AlwaysThrows (do
            let __do_lift ← get
            DR6.setB (__do_lift.Debug_Breakpoints_Matched or (0 : Bits 4))
            Clear_Debug_Traps
            IA32_DEBUGCTL.setBTF 0b0
            let __do_lift ← CPUID_PTTT
            if __do_lift = true then do
              let __r ← Unimplemented_Feature "DR Match Trigger Inputs" false true
              k __r
            else do
              modify ({ · with Execution_Debug_Cause := Debug_Cause.Debug_Trap })
              let __r ← liftM Report_Debug_Exception
              k __r) := fun k =>
        alwaysThrows_bind_right _ _ fun _ =>
        alwaysThrows_bind_right _ _ fun _ =>
        alwaysThrows_bind_right _ _ fun _ =>
        alwaysThrows_bind_right _ _ fun _ => h_end k
      refine (?_ : AlwaysThrows _) s () t h
      refine alwaysThrows_bind_right _ _ fun st1 =>
        alwaysThrows_ite st1.Debug_Single_Step_Trap_Detected _ _
          (fun _ => alwaysThrows_bind_right _ _ fun _ =>
            alwaysThrows_bind_right _ _ fun st2 =>
              alwaysThrows_ite st2.Debug_Task_Switch_Trap_Detected _ _
                (fun _ => alwaysThrows_bind_right _ _ fun _ =>
                  alwaysThrows_bind_right _ _ fun st3 =>
                    alwaysThrows_ite st3.Debug_Bus_Lock_Trap_Detected _ _
                      (fun _ => alwaysThrows_bind_right _ _ fun _ => h_b _)
                      (fun _ => h_b _))
                (fun _ => alwaysThrows_bind_right _ _ fun st3 =>
                  alwaysThrows_ite st3.Debug_Bus_Lock_Trap_Detected _ _
                    (fun _ => alwaysThrows_bind_right _ _ fun _ => h_b _)
                    (fun _ => h_b _)))
          (fun _ => alwaysThrows_bind_right _ _ fun st2 =>
            alwaysThrows_ite st2.Debug_Task_Switch_Trap_Detected _ _
              (fun _ => alwaysThrows_bind_right _ _ fun _ =>
                alwaysThrows_bind_right _ _ fun st3 =>
                  alwaysThrows_ite st3.Debug_Bus_Lock_Trap_Detected _ _
                    (fun _ => alwaysThrows_bind_right _ _ fun _ => h_b _)
                    (fun _ => h_b _))
              (fun _ => alwaysThrows_bind_right _ _ fun st3 =>
                alwaysThrows_ite st3.Debug_Bus_Lock_Trap_Detected _ _
                  (fun _ => alwaysThrows_bind_right _ _ fun _ => h_b _)
                  (fun _ => h_b _)))
    · simp only [htrap, Bool.false_eq_true, ↓reduceIte] at h
      exact htail h
  rw [specM_bind_run _ _ (hg s), specM_bind_run _ _ (hg s), specM_bind_run _ _ (hg s),
      specM_bind_run _ _ (hg s), specM_bind_run _ _ (hg s)] at hrun
  split at hrun
  · rw [specM_bind_run _ _ (hg s), specM_bind_run _ _ hr_rf] at hrun
    split at hrun
    · rw [specM_bind_run _ _ hb] at hrun
      exact hcont hrun
    · rw [specM_bind_run _ _ hz, specM_bind_run _ _ (specM_pure_run _ _)] at hrun
      exact hcont hrun
  · exact htail hrun

private theorem coreView_finishDecoded (p : Bool) (s : KernelState) :
    coreView (finishDecoded p s) = coreView s := by
  cases p <;> rfl

private theorem completeDecoded_keepsCore (p : Bool)
    (a : PartialSpecM X86.Exception KernelState Unit) (s t : KernelState)
    (r : Except (Error X86.Exception) Unit)
    (ha : ∀ r' t', a.run s = some (r', t') → coreView t' = coreView s)
    (hrun : (completeDecoded p a).run s = some (r, t)) :
    coreView t = coreView s := by
  cases h : a.run s with
  | none =>
    rw [completeDecoded_run_none p a h] at hrun
    cases hrun
  | some pr =>
    rcases pr with ⟨r', t'⟩
    have hc := ha r' t' h
    cases r' with
    | ok _ =>
      rw [completeDecoded_run_ok p a h] at hrun
      have ht : t = finishDecoded p t' := (congrArg Prod.snd (Option.some.inj hrun)).symm
      rw [ht]
      exact (coreView_finishDecoded p t').trans hc
    | error e =>
      rw [completeDecoded_run_error p a h] at hrun
      have ht : t = t' := (congrArg Prod.snd (Option.some.inj hrun)).symm
      rw [ht]
      exact hc

private theorem mem_takeWhile_of_mem {α : Type} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.takeWhile_cons] at hx
    cases hp : p a with
    | false => simp [hp] at hx
    | true =>
      simp only [hp, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hp
      · exact ih hx

theorem fetchAndExecute_keepsCore_of_strictEligible (s t : KernelState)
    (r : Except (Error X86.Exception) Unit)
    (hready : LinuxUserProofs.Platform.Translation.UserModeReady s)
    (bytes : List UInt8) (helig : strictEligible bytes = true)
    (hcode : CodeAt s.external s.RIP bytes)
    (hlow : s.RIP.toNat + bytes.length ≤ LinuxUserProofs.Memory.userLimit) :
    letI : X86.Machine.Bindings := profBindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    Fetch_And_Execute.run s = some (r, t) →
    coreView t = coreView s := by
  letI : X86.Machine.Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  letI := memoryModel tsc pf
  intro hrun
  have hgd : s.DR7.GD = 0 := dr7_gd_of_userModeReady hready
  have hsplit : bytes.takeWhile isScanPrefixB ++ bytes.dropWhile isScanPrefixB = bytes :=
    List.takeWhile_append_dropWhile
  have hpre : ∀ p ∈ bytes.takeWhile isScanPrefixB, ScanPrefix p := fun p hp =>
    scanPrefix_of_bool p (mem_takeWhile_of_mem hp)
  have hlen15 : bytes.length ≤ 15 := by
    unfold strictEligible at helig
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp helig).1
  have hmatch : (match bytes.dropWhile isScanPrefixB with
    | op :: tail =>
      if plainNonFF op then (bytes.takeWhile isScanPrefixB).length < 15
      else if op == 0xff then
        match tail with
        | modrm :: _ => (bytes.takeWhile isScanPrefixB).length < 15 && [0, 1, 2, 4, 6].contains (modrm.toNat / 8 % 8)
        | [] => false
      else if op == 0x0f then
        match tail with
        | op2 :: _ => (bytes.takeWhile isScanPrefixB).length + 1 < 15 && isEscapedOp op2
        | [] => false
      else false
    | [] => false) = true := (Bool.and_eq_true_iff.mp helig).2
  generalize hpreEq : bytes.takeWhile isScanPrefixB = pre at hsplit hpre hmatch
  generalize hrestEq : bytes.dropWhile isScanPrefixB = rest at hsplit hmatch
  cases rest with
  | nil => simp at hmatch
  | cons op tail =>
    subst hsplit
    have hbytesAt : BytesAt s s.RIP (pre ++ op :: tail) := hcode.bytesAt
    have hlow' : s.RIP.toNat + (pre ++ op :: tail).length ≤ memoryLimit KernelData := hlow
    have hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false :=
      scanContext_rex2_prefix_present _ _ _
    have hcs := LinuxUserProofs.flatCode64_of_validSegments _ hready.valid
    by_cases hplain : plainNonFF op = true
    · simp only [hplain, ↓reduceIte, decide_eq_true_eq] at hmatch
      rw [fetchAndExecute_scan_legacy0_of_fetchReady s hready pre op tail hpre
        (legacyOpcode_of_plainNonFF op hplain) hmatch hbytesAt hlow'] at hrun
      refine completeDecoded_keepsCore _ _ (afterFetches s (pre.length + 1)) t r (fun r' t' hd => ?_) hrun
      have hfetch := LinuxUserProofs.memFetch_run_of_bytesAt tsc pf s (pre.length + 1) hready hcode hlow
        pre.length (by simp) hmatch
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hfetch
      have hmode : In64BitMode (afterFetches s (pre.length + 2)) :=
        in64BitMode_of_flatCode64 hcs hready.lma
      exact decode0_plainNonFF tsc pf _ _ op hplain (afterFetches s (pre.length + 1)) (afterFetches s (pre.length + 2)) t' r' hgd hrex2 rfl hmode hfetch hd
    · simp only [hplain, Bool.false_eq_true, ↓reduceIte] at hmatch
      by_cases hff : op = 0xff
      · subst hff
        simp only [beq_self_eq_true, ↓reduceIte] at hmatch
        cases tail with
        | nil => simp at hmatch
        | cons modrm tail2 =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
          obtain ⟨hpre15, hgrp⟩ := hmatch
          rw [fetchAndExecute_scan_legacy0_of_fetchReady s hready pre 0xff (modrm :: tail2) hpre
            legacyOpcode_ff hpre15 hbytesAt hlow'] at hrun
          refine completeDecoded_keepsCore _ _ (afterFetches s (pre.length + 1)) t r (fun r' t' hd => ?_) hrun
          have hfetch := LinuxUserProofs.memFetch_run_of_bytesAt tsc pf s (pre.length + 1) hready hcode hlow
            pre.length (by simp) hpre15
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hfetch
          have hlen2 : pre.length + 1 < 15 := by
            simp only [List.length_append, List.length_cons] at hlen15; omega
          have hfetchM := LinuxUserProofs.memFetch_run_of_bytesAt tsc pf s (pre.length + 2) hready hcode hlow
            (pre.length + 1) (by simp) hlen2
          simp only [List.getElem_append_right (Nat.le_add_right _ 1), Nat.add_sub_cancel_left,
            List.getElem_cons_succ, List.getElem_cons_zero] at hfetchM
          have hadd : BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 pre.length)) 1#64 =
              BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1)) :=
            (BitVec.add_assoc s.RIP (BitVec.ofNat 64 pre.length) 1#64).trans
              (by rw [BitVec.ofNat_add]; rfl)
          rw [← hadd] at hfetchM
          have hmode : In64BitMode (afterFetches s (pre.length + 2)) :=
            in64BitMode_of_flatCode64 hcs hready.lma
          have hmode' : In64BitMode (afterFetches s (pre.length + 3)) :=
            in64BitMode_of_flatCode64 hcs hready.lma
          exact decode0_ff tsc pf _ _ modrm hgrp (afterFetches s (pre.length + 1)) (afterFetches s (pre.length + 2)) (afterFetches s (pre.length + 3)) t' r' hgd hrex2 rfl rfl hmode hmode' hfetch hfetchM hd
      · have hffB : (op == 0xff) = false := beq_false_of_ne hff
        simp only [hffB, Bool.false_eq_true, ↓reduceIte] at hmatch
        by_cases h0f : op = 0x0f
        · subst h0f
          simp only [beq_self_eq_true, ↓reduceIte] at hmatch
          cases tail with
          | nil => simp at hmatch
          | cons op2 tail2 =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
            obtain ⟨hpre14, hesc⟩ := hmatch
            rw [fetchAndExecute_scan_legacy1_of_fetchReady s hready pre op2 tail2 hpre
              (escaped_ne_38_3a op2 hesc) hpre14 hbytesAt hlow'] at hrun
            refine completeDecoded_keepsCore _ _ (afterFetches s (pre.length + 2)) t r (fun r' t' hd => ?_) hrun
            have hfetch := LinuxUserProofs.memFetch_run_of_bytesAt tsc pf s (pre.length + 2) hready hcode hlow
              (pre.length + 1) (by simp) hpre14
            simp only [List.getElem_append_right (Nat.le_add_right _ 1), Nat.add_sub_cancel_left,
              List.getElem_cons_succ, List.getElem_cons_zero] at hfetch
            have hmode : In64BitMode (afterFetches s (pre.length + 3)) :=
              in64BitMode_of_flatCode64 hcs hready.lma
            exact decode1_escaped tsc pf _ _ op2 hesc (afterFetches s (pre.length + 2)) (afterFetches s (pre.length + 3)) t' r' hgd hrex2 rfl hmode hfetch hd
        · have h0fB : (op == 0x0f) = false := beq_false_of_ne h0f
          simp only [h0fB, Bool.false_eq_true, ↓reduceIte] at hmatch

private theorem pkeeps_tryCatch_at {ε α : Type} {m : PartialSpecM ε KernelState α}
    {h : Error ε → PartialSpecM ε KernelState α} {s t : KernelState} {r : Except (Error ε) α}
    (hm : ∀ r1 t1, m.run s = some (r1, t1) → coreView t1 = coreView s)
    (hh : ∀ e, PKeeps (h e)) (hgd : s.DR7.GD = 0)
    (hrun : (tryCatch m h).run s = some (r, t)) : coreView t = coreView s := by
  cases hmr : m.run s with
  | none =>
    simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
      ExceptT.run, ExceptT.mk, Bind.bind, StateT.bind] at hrun
    change Option.bind (m.run s) _ = _ at hrun
    rw [hmr] at hrun; cases hrun
  | some p =>
    rcases p with ⟨r1, t1⟩
    have hc1 := hm r1 t1 hmr
    cases r1 with
    | ok a =>
      have h1 := partialSpecM_tryCatch_run m h hmr
      rw [h1] at hrun
      have ht : t = t1 := (congrArg Prod.snd (Option.some.inj hrun)).symm
      rw [ht]; exact hc1
    | error e =>
      have h1 := partialSpecM_tryCatch_run_error m h hmr
      rw [h1] at hrun
      exact (hh e t1 r t (dr7_gd_of_coreView hc1 hgd) hrun).trans hc1

private theorem pkeeps_bind_at {ε α β : Type} {m : PartialSpecM ε KernelState α}
    {f : α → PartialSpecM ε KernelState β} {s t : KernelState} {r : Except (Error ε) β}
    (hm : ∀ r1 t1, m.run s = some (r1, t1) → coreView t1 = coreView s)
    (hf : ∀ a, PKeeps (f a)) (hgd : s.DR7.GD = 0)
    (hrun : (m >>= f).run s = some (r, t)) : coreView t = coreView s := by
  cases hmr : m.run s with
  | none =>
    simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind] at hrun
    change Option.bind (m.run s) _ = _ at hrun
    rw [hmr] at hrun; cases hrun
  | some p =>
    rcases p with ⟨r1, t1⟩
    have hc1 := hm r1 t1 hmr
    cases r1 with
    | error e =>
      rw [partialSpecM_bind_run_error _ _ hmr] at hrun
      have ht : t = t1 := (congrArg Prod.snd (Option.some.inj hrun)).symm
      rw [ht]; exact hc1
    | ok a =>
      rw [partialSpecM_bind_run _ _ hmr] at hrun
      exact (hf a t1 r t (dr7_gd_of_coreView hc1 hgd) hrun).trans hc1

private theorem pkeeps_step_handler (tsc : BitVec 64) (pf : Bool) (movss : Bool) (exc : Error X86.Exception) :
    letI : X86.Machine.Bindings := profBindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    PKeeps (match exc with
      | .raised (.Exception_Taken _) => do
        X86.Runtime.liftTotal (Event_Blocked.setMOVSS_BLOCKING false)
        modify ({ · with Repeat_String_Operation := false })
        modify ({ · with Repeat_String_RF_Pending := false })
        modify ({ · with «MSRLIST::In_Process» := false })
      | .raised (.Exception_Info e) => do
        Handle_Exception e.vector e.linear_address e.error_code
        X86.Runtime.liftTotal (Event_Blocked.setMOVSS_BLOCKING false)
        modify ({ · with Repeat_String_Operation := false })
        modify ({ · with Repeat_String_RF_Pending := false })
        modify ({ · with «MSRLIST::In_Process» := false })
        if movss then
          X86.Runtime.liftTotal (Clear_Debug_Traps)
      | .raised (.Instruction_Ended _) => pure ()
      | _ => throw exc : PartialSpecM X86.Exception KernelState Unit) := by
  letI : X86.Machine.Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  have hmovss : Keeps (Event_Blocked.setMOVSS_BLOCKING (σ := KernelData) false) := fun _ _ => rfl
  have hclr : Keeps (Clear_Debug_Traps (σ := KernelData)) :=
    ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Clear_Debug_Traps
  cases exc with
  | raised ex =>
    cases ex with
    | Exception_Taken _ =>
      refine pkeeps_bind _ _ (pkeeps_liftTotal _ hmovss) fun _ =>
        pkeeps_bind _ _ (pkeeps_modify _ (fun _ _ => rfl)) fun _ =>
        pkeeps_bind _ _ (pkeeps_modify _ (fun _ _ => rfl)) fun _ =>
        pkeeps_modify _ (fun _ _ => rfl)
    | Exception_Info e =>
      have hhe : PKeeps (Handle_Exception (σ := KernelData) e.vector e.linear_address e.error_code) :=
        ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Handle_Exception
          e.vector e.linear_address e.error_code (hook_cpuid tsc) hook_deliver
      refine pkeeps_bind _ _ hhe fun _ =>
        pkeeps_bind _ _ (pkeeps_liftTotal _ hmovss) fun _ =>
        pkeeps_bind _ _ (pkeeps_modify _ (fun _ _ => rfl)) fun _ =>
        pkeeps_bind _ _ (pkeeps_modify _ (fun _ _ => rfl)) fun _ =>
        pkeeps_bind _ _ (pkeeps_modify _ (fun _ _ => rfl)) fun _ =>
        pkeeps_ite _ _ _ (fun _ => pkeeps_liftTotal _ hclr) (fun _ => pkeeps_pure ())
    | Instruction_Ended _ => exact pkeeps_pure ()
  | _ => exact pkeeps_throw _

private theorem pkeeps_step_postFetch (tsc : BitVec 64) (movss : Bool) :
    letI : X86.Machine.Bindings := profBindings tsc
    PKeeps (do
      if movss then
        X86.Runtime.liftTotal (Event_Blocked.setMOVSS_BLOCKING false)
      if (not (← get).Branch_Taken and not (← get).Repeat_String_Operation and not (← get).«MSRLIST::In_Process») then
        X86.Runtime.liftTotal (RIP.assign (← get).Next_IP)
        if (not (← X86.Runtime.liftTotal (In_64Bit_Mode))) then
          let original := (← get).RIP
          let updated := assignSlice original 32 32 (← Std.Bits.Zero 32)
          modify ({ · with RIP := updated }) : PartialSpecM X86.Exception KernelState Unit) := by
  letI : X86.Machine.Bindings := profBindings tsc
  have hmovss : Keeps (Event_Blocked.setMOVSS_BLOCKING (σ := KernelData) false) := fun _ _ => rfl
  have hrip : ∀ v, Keeps (RIP.assign (σ := KernelData) v) := fun _ _ _ => rfl
  have h64 : Keeps (In_64Bit_Mode (σ := KernelData)) :=
    ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.In_64Bit_Mode
  have hrest : PKeeps (do
      if (not (← get).Branch_Taken and not (← get).Repeat_String_Operation and not (← get).«MSRLIST::In_Process») then
        X86.Runtime.liftTotal (RIP.assign (← get).Next_IP)
        if (not (← X86.Runtime.liftTotal (In_64Bit_Mode))) then
          let original := (← get).RIP
          let updated := assignSlice original 32 32 (← Std.Bits.Zero 32)
          modify ({ · with RIP := updated }) : PartialSpecM X86.Exception KernelState Unit) := by
    refine pkeeps_bind _ _ pkeeps_get fun s1 =>
      pkeeps_bind _ _ pkeeps_get fun s2 =>
      pkeeps_bind _ _ pkeeps_get fun s3 => ?_
    split
    · refine pkeeps_bind _ _ pkeeps_get fun s4 =>
        pkeeps_bind _ _ (pkeeps_liftTotal _ (hrip _)) fun _ =>
        pkeeps_bind _ _ (pkeeps_liftTotal _ h64) fun b64 => ?_
      split
      · exact pkeeps_bind _ _ pkeeps_get fun _ =>
          pkeeps_bind _ _ (pkeeps_pure _) fun _ =>
          pkeeps_modify _ (fun _ _ => rfl)
      · exact pkeeps_pure ()
    · exact pkeeps_pure ()
  cases movss
  · simpa only [Bool.false_eq_true, ite_false] using hrest
  · simpa only [ite_true] using pkeeps_bind _ _ (pkeeps_liftTotal _ hmovss) fun _ => hrest

private theorem step_tryBody_keepsCore (s0 : KernelState) (branch movss : Bool)
    (hready : LinuxUserProofs.Platform.Translation.UserModeReady s0)
    (hevent : s0.Current_Event = .No_Event)
    (bytes : List UInt8) (helig : strictEligible bytes = true)
    (hcode : CodeAt s0.external s0.RIP bytes)
    (hlow : s0.RIP.toNat + bytes.length ≤ LinuxUserProofs.Memory.userLimit) :
    letI : X86.Machine.Bindings := profBindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    ∀ r1 t1,
    (do
      if (not (← X86.Runtime.liftTotal (Handle_Asynchronous_Event))) then
        match (← get).Thread_Status with
        | Thread_Status_Type.THREAD_ACTIVE => do
          if (((← X86.Runtime.liftTotal (In_PVI_Mode)) or (← X86.Runtime.liftTotal (In_VME_Mode))) and
              (← X86.Runtime.liftTotal (RFLAGS.VIF)) == 0b1 and (← X86.Runtime.liftTotal (RFLAGS.VIP)) == 0b1) then
            liftM (Report_General_Protection_Exception (← Std.Bits.Zero 32))
          X86.Runtime.liftTotal (Check_Debug_Traps branch)
          X86.Runtime.liftTotal (RFLAGS.setRF 0b0)
          modify ({ · with Repeat_String_RF_Pending := false })
          Fetch_And_Execute
          if movss then
            X86.Runtime.liftTotal (Event_Blocked.setMOVSS_BLOCKING false)
          if (not (← get).Branch_Taken and not (← get).Repeat_String_Operation and not (← get).«MSRLIST::In_Process») then
            X86.Runtime.liftTotal (RIP.assign (← get).Next_IP)
            if (not (← X86.Runtime.liftTotal (In_64Bit_Mode))) then
              let original := (← get).RIP
              let updated := assignSlice original 32 32 (← Std.Bits.Zero 32)
              modify ({ · with RIP := updated })
        | Thread_Status_Type.THREAD_HALTED => do
          X86.Runtime.liftTotal (Check_Debug_Traps false)
        | Thread_Status_Type.THREAD_SHUTDOWN => pure ()
        | Thread_Status_Type.THREAD_WAIT_FOR_SIPI => pure ()
        | Thread_Status_Type.THREAD_MWAITING => pure ()
        | Thread_Status_Type.THREAD_WAIT_FOR_WAKEUP => pure ()
      else do
        modify ({ · with Repeat_String_Operation := false })
        modify ({ · with Repeat_String_RF_Pending := false })
        modify ({ · with «MSRLIST::In_Process» := false }) :
      PartialSpecM X86.Exception KernelState Unit).run s0 = some (r1, t1) →
    coreView t1 = coreView s0 := by
  letI : X86.Machine.Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  intro r1 t1 hrun
  have hgd0 : s0.DR7.GD = 0 := dr7_gd_of_userModeReady hready
  let s1 : KernelState := { s0 with
    Current_Event := .No_Event
    Event_Blocked := { s0.Event_Blocked with STI_BLOCKING := false } }
  have hs1_core : coreView s1 = coreView s0 := by
    simp only [coreView, s1, hevent]
  have hs1_ready : LinuxUserProofs.Platform.Translation.UserModeReady s1 :=
    userModeReady_of_coreView hs1_core hready
  have hs1_gd : s1.DR7.GD = 0 := dr7_gd_of_coreView hs1_core hgd0
  have hasync : (Handle_Asynchronous_Event (σ := KernelData)).run s0 = (.ok false, s1) :=
    handleAsync_noEvent tsc pf hevent
  rw [partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hasync)] at hrun
  simp only [Bool.not_false, ↓reduceIte, partialSpecM_get_bind_run] at hrun
  cases hts : s1.Thread_Status with
  | THREAD_SHUTDOWN | THREAD_WAIT_FOR_SIPI | THREAD_MWAITING | THREAD_WAIT_FOR_WAKEUP =>
    simp only [hts, partialSpecM_pure_run] at hrun
    have ht : t1 = s1 := (congrArg Prod.snd (Option.some.inj hrun)).symm
    rw [ht]; exact hs1_core
  | THREAD_HALTED =>
    simp only [hts] at hrun
    have hchk : Keeps (Check_Debug_Traps (σ := KernelData) false) := by
      unfold Check_Debug_Traps
      rw [accelerated_eq_self]
      exact ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Check_Debug_Traps.source
        false (hook_cpuid tsc) hook_unimpl
    exact (pkeeps_liftTotal _ hchk s1 r1 t1 hs1_gd hrun).trans hs1_core
  | THREAD_ACTIVE =>
    simp only [hts] at hrun
    have hcr4 := cr4_virt_of_userModeReady hs1_ready
    rw [partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ (inPVIMode_run s1 hcr4))] at hrun
    rw [partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ (inVMEMode_run s1 hcr4))] at hrun
    have hvif : X86.RFLAGS.VIF.run s1 = (.ok (BitVec.extractLsb' 19 1 s1.RFLAGS), s1) := rfl
    have hvip : X86.RFLAGS.VIP.run s1 = (.ok (BitVec.extractLsb' 20 1 s1.RFLAGS), s1) := rfl
    rw [partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hvif)] at hrun
    rw [partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hvip)] at hrun
    simp only [HOr.hOr, OrOp.or, strictOr, HAnd.hAnd, AndOp.and, strictAnd,
      Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrun
    cases hdbg : (Check_Debug_Traps branch).run s1 with
    | mk rdbg s2 =>
      cases rdbg with
      | error e =>
        have hdbg' : (X86.Runtime.liftTotal (Check_Debug_Traps branch)).run s1 = some (.error e, s2) :=
          congrArg some hdbg
        rw [partialSpecM_bind_run_error _ _ hdbg'] at hrun
        have ht : t1 = s2 := (congrArg Prod.snd (Option.some.inj hrun)).symm
        have hchk : Keeps (Check_Debug_Traps (σ := KernelData) branch) := by
          unfold Check_Debug_Traps
          rw [accelerated_eq_self]
          exact ProvableZdr.Gate.Proof.Census.KeepsCore.Thm.X86.Helpers.Check_Debug_Traps.source
            branch (hook_cpuid tsc) hook_unimpl
        have h2 := hchk s1 hs1_gd
        rw [hdbg] at h2
        rw [ht]; exact h2.trans hs1_core
      | ok _ =>
        rw [partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hdbg)] at hrun
        obtain ⟨hs2_core, hs2_rip, hs2_ext⟩ := checkDebugTraps_ok_keeps tsc branch hs1_ready hdbg
        have hrf : (X86.RFLAGS.setRF 0b0).run s2 =
            (.ok (), { s2 with RFLAGS := X86.Runtime.setSlice s2.RFLAGS 16 1 0b0 }) := rfl
        rw [partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hrf)] at hrun
        rw [partialSpecM_modify_bind_run] at hrun
        let s3 : KernelState := { { s2 with RFLAGS := X86.Runtime.setSlice s2.RFLAGS 16 1 0b0 } with
          Repeat_String_RF_Pending := false }
        have hs3_core : coreView s3 = coreView s0 := by
          have h1 : coreView s3 = coreView s2 := by
            change coreView { s2 with
              RFLAGS := X86.Runtime.setSlice s2.RFLAGS 16 1 0b0
              Repeat_String_RF_Pending := false } = coreView s2
            exact coreView_setRFLAGS_slice s2 16 1 0b0 (by decide) (by decide)
          exact (h1.trans hs2_core).trans hs1_core
        have hs3_ready : LinuxUserProofs.Platform.Translation.UserModeReady s3 :=
          userModeReady_of_coreView hs3_core hready
        have hs3_gd : s3.DR7.GD = 0 := dr7_gd_of_coreView hs3_core hgd0
        have hs3_rip : s3.RIP = s0.RIP := hs2_rip
        have hs3_ext : s3.external = s0.external := hs2_ext
        have hcode3 : CodeAt s3.external s3.RIP bytes := by rw [hs3_ext, hs3_rip]; exact hcode
        have hlow3 : s3.RIP.toNat + bytes.length ≤ LinuxUserProofs.Memory.userLimit := by rw [hs3_rip]; exact hlow
        have hfe := fun rf tf h =>
          fetchAndExecute_keepsCore_of_strictEligible tsc pf s3 tf rf hs3_ready bytes helig hcode3 hlow3 h
        exact (pkeeps_bind_at hfe (fun _ => pkeeps_step_postFetch tsc movss) hs3_gd hrun).trans hs3_core

/-- Any accepted `X86.Machine.step` at a `strictEligible` user-mode instruction preserves `coreView`
(and hence `RFLAGS.DF`, `UserModeReady`, `Current_Event`, and `DR7.GD`). -/
theorem step_keepsCore_of_strictEligible (s u : KernelState)
    (hready : LinuxUserProofs.Platform.Translation.UserModeReady s)
    (hevent : s.Current_Event = .No_Event)
    (bytes : List UInt8) (helig : strictEligible bytes = true)
    (hcode : CodeAt s.external s.RIP bytes)
    (hlow : s.RIP.toNat + bytes.length ≤ LinuxUserProofs.Memory.userLimit) :
    letI : X86.Machine.Bindings := profBindings tsc
    X86.Machine.step s (Attempt.translation pf) Attempt.delivery = some (.next u) →
    coreView u = coreView s := by
  letI : X86.Machine.Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  intro hstep
  unfold X86.Machine.step at hstep
  cases hrun : X86.Helpers.Step.run s with
  | none => rw [hrun] at hstep; cases hstep
  | some pr =>
    rcases pr with ⟨r, t⟩
    rw [hrun] at hstep
    cases r with
    | error e => cases e <;> cases hstep
    | ok _ =>
      cases hstep
      have hgd : s.DR7.GD = 0 := dr7_gd_of_userModeReady hready
      unfold X86.Helpers.Step at hrun
      simp only [partialSpecM_get_bind_run, partialSpecM_modify_bind_run,
        partialSpecM_liftTotal_modify_bind_run, X86.Concurrent_Exception.setvalid,
        X86.Default_Error_Code.assign, x86_runtime, pure_bind] at hrun
      let s0 := resetStepFields s
      have hs0_core : coreView s0 = coreView s := rfl
      have hs0_ready : LinuxUserProofs.Platform.Translation.UserModeReady s0 :=
        userModeReady_of_coreView hs0_core hready
      have hs0_gd : s0.DR7.GD = 0 := dr7_gd_of_coreView hs0_core hgd
      have hbody := step_tryBody_keepsCore tsc pf s0 s.Branch_Taken s.Event_Blocked.MOVSS_BLOCKING
        hs0_ready hevent bytes helig hcode hlow
      have hhand := pkeeps_step_handler tsc pf s.Event_Blocked.MOVSS_BLOCKING
      exact (pkeeps_bind_at (fun r1 t1 h => pkeeps_tryCatch_at hbody hhand hs0_gd h)
        (fun _ => pkeeps_liftTotal _ hook_traceCycle) hs0_gd hrun).trans hs0_core

/-! ### Zero-restart extraction for `Attempt.run` when `backing.nextPage` is unchanged -/

private theorem writeByte_nextPage (k : KernelData) (a : BitVec 64) (b : UInt8) :
    (PhysicalMemory.write k a b).backing.nextPage = k.backing.nextPage := by
  change (Machine.Platform.writeByte k a.toNat b).backing.nextPage = k.backing.nextPage
  unfold Machine.Platform.writeByte
  split
  · rfl
  · unfold AddressSpace.writeByte
    split <;> rfl

private theorem memStore_nextPage {n : Nat} (k : KernelData) (a : BitVec 64) (v : BitVec n) :
    (memStore k a v).backing.nextPage = k.backing.nextPage := by
  unfold memStore
  have hfold : ∀ (ls : List Nat) (m : KernelData),
      (ls.foldl (fun m i => PhysicalMemory.write m (a + BitVec.ofNat 64 i)
        (UInt8.ofNat (v.toNat >>> (8 * i)))) m).backing.nextPage = m.backing.nextPage := by
    intro ls
    induction ls with
    | nil => intro m; rfl
    | cons i ls ih =>
      intro m
      simp only [List.foldl_cons]
      rw [ih, writeByte_nextPage]
  exact hfold _ k

theorem applyWrites_nextPage (s : KernelState) (ws : List Write) :
    (applyWrites s ws).external.backing.nextPage = s.external.backing.nextPage := by
  unfold applyWrites
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons]
    rw [ih]
    cases w with
    | mk dst val =>
      cases dst <;> simp [Write.apply, Operand.write, memStore_nextPage]

private theorem classify_completed_eq {tid : Tid} {s u : KernelState}
    (h : Attempt.classify tid s = .completed u) : u = s := by
  unfold Attempt.classify at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i t _
      cases hp : t.phase <;> simp only [hp] at h <;>
        repeat' first | split at h | contradiction
      all_goals cases h; rfl

private theorem growStack_count_pos {kernel : KernelData} {spaceId : AddressSpaceId}
    {limits : ResourceLimits} {address start count : Nat}
    {permissions : AddressSpace.Permissions} {kind : AddressSpace.BackingKind}
    (h : StackGrowth.outcome kernel spaceId limits address = .grows start count permissions kind) :
    0 < count := by
  unfold StackGrowth.outcome at h
  cases hs : kernel.space? spaceId with
  | none => simp [hs] at h
  | some sp =>
    simp only [hs] at h
    split at h
    · cases h
    · cases hgt : sp.mappings.getEntryGT? (address / BackingStore.pageSize) with
      | none => simp [hgt] at h
      | some above =>
        obtain ⟨stackStart, stack⟩ := above
        simp only [hgt] at h
        split at h
        · cases h
        · split at h
          · cases h
          · cases h
            have hlt := (VM.entryGT_iff sp.mappings (address / BackingStore.pageSize) stackStart stack).mp hgt
            omega

private theorem runRestarting_nextPage_le (tid : Tid) (tsc : BitVec 64) (pf : Bool)
    (fail : Option Nat) (fuel : Nat) (bits : List Bool) (s u : KernelState)
    (h : Attempt.runRestarting Machine.Profile.platform tid tsc pf fail (fun _ _ => {}) fuel bits s = .completed u) :
    s.external.backing.nextPage ≤ u.external.backing.nextPage := by
  induction fuel generalizing fail bits s with
  | zero => cases h
  | succ fuel ih =>
    unfold Attempt.runRestarting at h
    split at h
    · cases h
    · split at h
      all_goals first | (cases h; done) | skip
      rename_i after hstep
      have hfr := LinuxUserProofs.Generated.generated_platform_frame (attemptState s bits) after tsc pf hstep
      have hle1 : s.external.backing.nextPage ≤ after.external.backing.nextPage := hfr.cursor
      cases hcl : Attempt.classify tid after with
      | reject | syscall _ | gap _ => rw [hcl] at h; cases h
      | completed v =>
        rw [hcl] at h
        cases h
        have hv := classify_completed_eq hcl
        subst hv
        exact hle1
      | trap trap stopped =>
        simp only [hcl] at h
        obtain ⟨rfl, _⟩ := classify_trap hcl
        cases hrep : Attempt.repairWrite? stopped.external tid trap with
        | some repaired =>
          simp only [hrep] at h
          have hcur := ProvableZdr.Gate.Proof.Files.repairWrite_cursor hrep
          have hle2 : repaired.backing.nextPage ≤ u.external.backing.nextPage := ih fail _ _ h
          dsimp only [BackingStore.PageId] at *; omega
        | none =>
          simp only [hrep] at h
          cases hgrow : Attempt.growStack? stopped.external tid trap (fail == some 0) with
          | none => rw [hgrow] at h; cases h
          | some repaired =>
            simp only [hgrow] at h
            obtain ⟨_, _, task, start, count, perms, kind, _, _, rfl⟩ := growStack?_eq_some hgrow
            have hcur := VM.stackGrowth_nextPage stopped.external task.space start count perms kind
            have hle2 : ((StackGrowth.grow stopped.external task.space start count perms kind).modifyTask tid
                (fun task => { task with phase := .user })).backing.nextPage ≤ u.external.backing.nextPage :=
              ih _ _ _ h
            change (StackGrowth.grow stopped.external task.space start count perms kind).backing.nextPage ≤
              u.external.backing.nextPage at hle2
            dsimp only [BackingStore.PageId] at *; omega

/-- When an `Attempt.run` completes without increasing `backing.nextPage`, it must have succeeded
on its very first `X86.Machine.step` with zero copy-on-write or stack-growth restarts. -/
theorem run_first_step_of_nextPage {tid : Tid} {s u : KernelState}
    {task : KernelData.UserExecution s.external tid} {inputs : StepInputs}
    (hrun : Attempt.run Machine.Profile.platform s task inputs = .completed u)
    (hnp : u.external.backing.nextPage = s.external.backing.nextPage) :
    letI : X86.Machine.Bindings := profBindings inputs.tsc
    X86.Machine.step (attemptState s inputs.bits)
      (Attempt.translation inputs.pageFaultPresent) Attempt.delivery = some (.next u) := by
  letI : X86.Machine.Bindings := profBindings inputs.tsc
  unfold Attempt.run at hrun
  split at hrun
  · cases hrun
  · unfold Attempt.runRestarting at hrun
    split at hrun
    · cases hrun
    · split at hrun
      all_goals first | (cases hrun; done) | skip
      rename_i after hstep
      have hfr := LinuxUserProofs.Generated.generated_platform_frame (attemptState s inputs.bits) after
        inputs.tsc inputs.pageFaultPresent hstep
      have hle1 : s.external.backing.nextPage ≤ after.external.backing.nextPage := hfr.cursor
      cases hcl : Attempt.classify tid after with
      | reject | syscall _ | gap _ => rw [hcl] at hrun; cases hrun
      | completed v =>
        rw [hcl] at hrun
        cases hrun
        have hv := classify_completed_eq hcl
        subst hv
        exact hstep
      | trap trap stopped =>
        simp only [hcl] at hrun
        obtain ⟨rfl, _⟩ := classify_trap hcl
        cases hrep : Attempt.repairWrite? stopped.external tid trap with
        | some repaired =>
          simp only [hrep] at hrun
          have hcur := ProvableZdr.Gate.Proof.Files.repairWrite_cursor hrep
          have hle2 : repaired.backing.nextPage ≤ u.external.backing.nextPage :=
            runRestarting_nextPage_le tid inputs.tsc inputs.pageFaultPresent
              inputs.failingStackGrowth _ _ _ u hrun
          dsimp only [BackingStore.PageId] at *; omega
        | none =>
          simp only [hrep] at hrun
          cases hgrow : Attempt.growStack? stopped.external tid trap (inputs.failingStackGrowth == some 0) with
          | none => rw [hgrow] at hrun; cases hrun
          | some repaired =>
            simp only [hgrow] at hrun
            obtain ⟨_, _, t', start, count, perms, kind, _, hout, rfl⟩ := growStack?_eq_some hgrow
            have hpos := growStack_count_pos hout
            have hcur := VM.stackGrowth_nextPage stopped.external t'.space start count perms kind
            have hle2 : ((StackGrowth.grow stopped.external t'.space start count perms kind).modifyTask tid
                (fun task => { task with phase := .user })).backing.nextPage ≤ u.external.backing.nextPage :=
              runRestarting_nextPage_le tid inputs.tsc inputs.pageFaultPresent _ _ _ _ u hrun
            change (StackGrowth.grow stopped.external t'.space start count perms kind).backing.nextPage ≤
              u.external.backing.nextPage at hle2
            dsimp only [BackingStore.PageId] at *; omega

end ProfileHooks

end ProvableZdr.Gate.Proof.Census.KeepsCore.Step
