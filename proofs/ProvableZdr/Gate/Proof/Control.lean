import LinuxUserProofs.Process.SocketProjection
import LinuxUserProofs.Process.SyscallPrefix
import ProvableZdr.Gate.Img.Image
import ProvableZdr.Gate.Contracts.Boot.Fetch
import ProvableZdr.Gate.Proof.Invocation
import ProvableZdr.Gate.Proof.ScrubInputs
import ProvableZdr.Gate.Proof.ParentProcess
import ProvableZdr.Gate.Proof.Dispatcher
import ProvableZdr.Gate.Proof.SegmentLayout
import ProvableZdr.Gate.Proof.PrivateWrites
import ProvableZdr.Gate.Proof.PageSeparation

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs
open X86Proofs.VM (Body Entry)
open X86Proofs.Lift (OpOn)

namespace Control

local instance : X86.Machine.Bindings := Platform.Profile.bindings 0

structure Location where
  entry : Entry KernelData
  block : Nat
  instruction : Nat
  body : Body KernelData

private def blockCount : X86Proofs.VM.NatTable → Nat
  | .nil => 0
  | .node _ l r => 1 + blockCount l + blockCount r

private noncomputable def locateIn (pc : BitVec 64) (e : Entry KernelData) : Option Location := do
  let fc := e.fn.code
  guard (e.place.base.toNat ≤ pc.toNat && pc.toNat < e.place.base.toNat + fc.bytes.length)
  let j ← fc.instrs.findIdx? fun ol => e.place.base.toNat + ol.1 == pc.toNat
  let b ← (List.range (blockCount fc.firsts)).find? fun b =>
    fc.firsts.get b ≤ j && j < fc.firsts.get b + (e.func.counts b).length
  let body ← e.func.blocks b
  return ⟨e, b, j, body⟩

/-- Give an exact entry ownership of its first instruction. A preceding function
can end with a synthetic cut at that same PC inside its emitted byte interval. -/
noncomputable def locate (pc : BitVec 64) : Option Location := do
  guard (ReleasePC.reached pc.toNat)
  match Img.entries.find? (fun e => e.place.base == pc) with
  | some e => locateIn pc e
  | none => Img.entries.findSome? (locateIn pc)

/-- Preconditions of actual .exec operations at this instruction address. Kernel
terminators (including SYSCALL) are interpreted by their kernel block certificate. -/
def guards (pc : BitVec 64) (s : KernelState) {n : Nat} : Body KernelData n → Prop
  | .terminate _ => True
  | .letOp op _ rest =>
    (match op with
     | .exec addr pre eff _ => pc = addr → X86Proofs.Lift.Guard Img.code pre eff s s.external
     | _ => True) ∧ guards pc s rest

/-- What the guard of a PID-1 instruction reads of a state: the user context, the current address
space, and the bytes read through it. A peer's socket update keeps it (`GuardFrame.of_view`), and
so does an edge that keeps PID 1's context, its address space and the bytes it reads (a PID 1
parked while other tasks run and switched back in). -/
structure GuardFrame (t s : KernelState) : Prop where
  context : Machine.ThreadContext.capture t = Machine.ThreadContext.capture s
  space : LinuxUserProofs.Memory.space t.external = LinuxUserProofs.Memory.space s.external
  bytes : ∀ a, memByte t.external a = memByte s.external a

namespace GuardFrame

theorem refl (s : KernelState) : GuardFrame s s := ⟨rfl, rfl, fun _ => rfl⟩

theorem trans {t u s : KernelState} (f : GuardFrame t u) (g : GuardFrame u s) : GuardFrame t s :=
  ⟨f.context.trans g.context, f.space.trans g.space, fun a => (f.bytes a).trans (g.bytes a)⟩

/-- States equal but for their network objects. -/
theorem of_machine {t s : KernelState}
    (same : EngineProjection.withoutNetworkObjects t = EngineProjection.withoutNetworkObjects s) :
    GuardFrame t s := by
  refine ⟨?_, ?_, fun a => ?_⟩
  · have e := congrArg Machine.ThreadContext.capture same
    exact e
  · have e := congrArg (fun x : KernelState => LinuxUserProofs.Memory.space x.external) same
    exact e
  · have e := congrArg (fun x : KernelState => memByte x.external a) same
    exact e

/-- A peer's socket update. -/
theorem of_view {t s : KernelState}
    (view : EngineProjection.engineSocketView t = EngineProjection.engineSocketView s) :
    GuardFrame t s :=
  of_machine (congrArg EngineProjection.EngineSocketView.machine view)

theorem rip {t s : KernelState} (f : GuardFrame t s) : t.RIP = s.RIP :=
  congrArg Machine.ThreadContext.RIP f.context

theorem gpr {t s : KernelState} (f : GuardFrame t s) : t.GPR = s.GPR :=
  congrArg Machine.ThreadContext.GPR f.context

theorem regValue {t s : KernelState} (f : GuardFrame t s) (r : X86.Syntax.Reg) :
    t.regValue r = s.regValue r := by
  unfold X86.State.regValue; rw [f.gpr]

theorem stackPtr {t s : KernelState} (f : GuardFrame t s) : X86Proofs.stackPtr t = X86Proofs.stackPtr s := by
  unfold X86Proofs.stackPtr; rw [f.gpr]

theorem pushAddr {t s : KernelState} (f : GuardFrame t s) : X86Proofs.pushAddr t = X86Proofs.pushAddr s := by
  unfold X86Proofs.pushAddr; rw [f.stackPtr]

theorem readable {t s : KernelState} (f : GuardFrame t s) (a : BitVec 64) (len : Nat) :
    Readable t.external a len ↔ Readable s.external a len :=
  ⟨fun r => ⟨r.1, Accessible.of_space f.space.symm r.2⟩,
    fun r => ⟨r.1, Accessible.of_space f.space r.2⟩⟩

theorem writable {t s : KernelState} (f : GuardFrame t s) (code : X86.UserProcess.CodeMap) (a : BitVec 64)
    (len : Nat) : Writable code t.external a len ↔ Writable code s.external a len :=
  ⟨fun w => ⟨w.1, Accessible.of_space f.space.symm w.2.1, fun x m => Apart.of_space f.space.symm (w.2.2 x m)⟩,
    fun w => ⟨w.1, Accessible.of_space f.space w.2.1, fun x m => Apart.of_space f.space (w.2.2 x m)⟩⟩

/-- States in the frame are observationally equal (`X86Proofs.Obs`): an instruction's operands
read the same at both. -/
theorem obs {t s : KernelState} (f : GuardFrame t s) : X86Proofs.Obs t s := by
  have c {α : Type} (g : Machine.ThreadContext → α) : g (Machine.ThreadContext.capture t) =
      g (Machine.ThreadContext.capture s) := congrArg g f.context
  refine ⟨c (·.GPR), f.bytes, c (·.ZMM), congrArg _ (c (·.RFLAGS)), c (·.MXCSR), c (·.FP87),
    congrArg _ (c (·.FP87_Status)), c (·.FP87_Tag_Word), c (·.FP87_Control), ?_, c (·.CS),
    congrArg _ (c (·.FS)), congrArg _ (c (·.GS))⟩
  have fip := c (·.FP87_FIP); have fdp := c (·.FP87_FDP); have fop := c (·.FP87_FOP)
  have fcs := c (·.FP87_FCS); have fds := c (·.FP87_FDS)
  simp only [Machine.ThreadContext.capture] at fip fdp fop fcs fds
  simp only [X86Proofs.fpuPtrOf, fip, fdp, fop, fcs, fds]

theorem stackTop {t s : KernelState} (f : GuardFrame t s) :
    X86Proofs.stackTop t = X86Proofs.stackTop s := by
  unfold X86Proofs.stackTop
  rw [f.stackPtr]
  exact f.obs.read_mem _

end GuardFrame

structure GateInstruction (s : KernelState) : Prop where
  /-- Between two PID-1 instructions a peer can update its socket, and other tasks can run while
  PID 1 is parked. The next instruction retains its guard at every state with the same user
  context, address space and readable bytes (`GuardFrame`). -/
  guardedLocation : ∃ loc, locate s.RIP = some loc ∧
    ∀ (t : KernelState), GuardFrame t s →
    ∀ inputs : StepInputs, guards t.RIP (attemptState t inputs.bits) loc.body
  mid : ∀ inputs : StepInputs, ReadyMidRepAt inputs.tsc inputs.pageFaultPresent s
  repeated : s.Repeat_String_Operation = true → s.RIP.toNat ∈ ReleasePC.repeatString ∧
    RepStringAt s.external s.RIP

/-- The socket-view accessor retained for callers that only need a peer network update. -/
theorem GateInstruction.framedLocation {s} (gate : GateInstruction s) :
    ∃ loc, locate s.RIP = some loc ∧
      ∀ t : KernelState, EngineProjection.engineSocketView t = EngineProjection.engineSocketView s →
        ∀ inputs : StepInputs, guards t.RIP (attemptState t inputs.bits) loc.body := by
  obtain ⟨loc, found, guard⟩ := gate.guardedLocation
  exact ⟨loc, found, fun t view => guard t (GuardFrame.of_view view)⟩

/-- Reuse the checked guard at a restored context, including for any later frame at that context. -/
theorem GateInstruction.location_of_frame {s u} (gate : GateInstruction s) (frame : GuardFrame u s) :
    ∃ loc, locate u.RIP = some loc ∧ ∀ t : KernelState, GuardFrame t u →
      ∀ inputs : StepInputs, guards t.RIP (attemptState t inputs.bits) loc.body := by
  obtain ⟨loc, found, guard⟩ := gate.guardedLocation
  exact ⟨loc, frame.rip ▸ found, fun t next => guard t (next.trans frame)⟩

theorem GateInstruction.location {s} (gate : GateInstruction s) :
    ∃ loc, locate s.RIP = some loc ∧ ∀ inputs : StepInputs,
      guards s.RIP (attemptState s inputs.bits) loc.body := by
  obtain ⟨loc,found,guard⟩ := gate.guardedLocation
  exact ⟨loc,found,guard s (GuardFrame.refl s)⟩

theorem GateInstruction.network {s u} (gate : GateInstruction s)
    (view : EngineProjection.engineSocketView u = EngineProjection.engineSocketView s) :
    GateInstruction u := by
  have same := congrArg EngineProjection.EngineSocketView.machine view
  have project {α : Sort _} (g : KernelState → α) := congrArg g same
  have pc := project (·.RIP)
  change u.RIP = s.RIP at pc
  refine ⟨gate.location_of_frame (GuardFrame.of_view view),?_,?_⟩
  · intro i
    have cpu := project (fun x => {x with external := u.external})
    change u = {s with external := u.external} at cpu
    rw [cpu]
    exact EngineProjection.ready_replaceKernel {s with Repeat_String_Operation := false}
      u.external i.tsc i.pageFaultPresent (gate.mid i)
  · intro repeating
    have flag := project (·.Repeat_String_Operation)
    change u.Repeat_String_Operation = s.Repeat_String_Operation at flag
    obtain ⟨inside,op⟩ := gate.repeated (flag ▸ repeating)
    have bytes := congrArg (fun x : KernelState => RepStringAt x.external x.RIP) same
    exact ⟨pc ▸ inside,bytes.symm ▸ op⟩

theorem GateInstruction.ready {s} (gate : GateInstruction s)
    (pc : s.RIP.toNat ∉ ReleasePC.repeatString) (i : StepInputs) :
    ReadyToStepAt i.tsc i.pageFaultPresent s := by
  apply (gate.mid i).ready
  cases flag : s.Repeat_String_Operation with
  | false => rfl
  | true => exact (pc (gate.repeated flag).1).elim

theorem GateInstruction.pre {s loc} (gate : GateInstruction s)
    (pos : locate s.RIP = some loc) (i : StepInputs) :
    guards s.RIP (attemptState s i.bits) loc.body := by
  obtain ⟨actual, found, pre⟩ := gate.location
  cases Option.some.inj (found.symm.trans pos)
  exact pre i

/-- A still-live invocation at an arbitrary prefix. The exact intervening edges
are retained and the RAM path left to run is tied to this call's original final state. -/
def LiveCrypto (h : List Spec.Gate.Edge) (s : KernelState) : Prop :=
  ∃ pre e suffix im ret, h = pre ++ e :: suffix ∧ CryptoCall im e ret ∧
    ∃ c : @CertifiedInvocation (Platform.Profile.bindings 0) im e ret,
      CryptoBridge.Edges pid1 (fun _ _ _ => True) e.after suffix s ∧
      (∀ edge ∈ suffix, edge.after.external.current = some pid1 →
        ¬ (edge.after.RIP = c.boundary.rip ∧ edge.after.regValue .rsp = c.boundary.rsp)) ∧
      ∃ r n, @LinuxUserProofs.Bridge.Path (Platform.Profile.bindings 0) c.boundary n r c.final ∧ c.live r s

def selected (s : KernelState) : Prop := s.external.current = some pid1 ∧
  (s.external.task? pid1).any (fun t => t.phase.isUser) = true

structure MachineControl (h : List Spec.Gate.Edge) (s : KernelState) : Prop where
  space : (s.external.task? pid1).isSome → VM.CodeInSpace Img.image s.external ⟨0⟩
  mappings : ∀ old cur, ((h.head?.map (·.before)).getD s).external.space? ⟨0⟩ = some old →
    s.external.space? ⟨0⟩ = some cur → ∀ x ∈ Img.image.code,
      cur.mappingAt? x.1.toNat = old.mappingAt? x.1.toNat
  user : selected s → ∃ ref, s.external.userExecution? pid1 = some ref ∧ ref.task.space = ⟨0⟩
  code : selected s → CodeIn Img.image.code s
  syscall : selected s → VM.SyscallSetup s
  control : selected s → GateInstruction s ∨ LiveCrypto h s
  scrub : ScrubProgress h s
  images : ImageLayout h s
  dispatcher : DispatcherFrame s
  privateWrites : PrivateWrites s.external
  backingPages : PrivateBacking s

/-- No two virtual addresses in PID 1's address space refer to the same
physical backing byte, including addresses outside the static image. -/
theorem MachineControl.separateBacking {h s} (m : MachineControl h s) (space : AddressSpace)
    (found : s.external.space? ⟨0⟩ = some space) : CryptoBridge.SeparateBacking space :=
  (m.backingPages space found).separate

theorem MachineControl.fetch {h s} (m : MachineControl h s) (active : selected s)
    {code : CodeMap} (sub : ∀ x ∈ code, x ∈ Img.code) : CodeIn code s :=
  CodeIn.mono sub (m.code active)

/-- Every active external instruction is in its own marked text segment. A
gate-owned address, such as a pre-wait wrapper, eliminates the crypto branch. -/
theorem LiveCrypto.outside_gate {h s} (call : LiveCrypto h s) (active : selected s)
    (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000) : False := by
  obtain ⟨_, _, _, im, _, _, _, c, _, _, r, _, _, live⟩ := call
  obtain ⟨bytes, site, _⟩ := c.formBytes (c.cert.covered live active.1)
  have ip : r.RIP = s.RIP := (c.active live active.1).1.rip
  rw [ip] at site
  obtain ⟨i, bound, eqn, _, _⟩ := site
  cases im with
  | p256 =>
    change s.RIP.toNat = 0x100000 + i at eqn
    have : CryptoBridge.p256Text.lengths.size < 0x300000 := by decide +kernel
    change i < CryptoBridge.p256Text.lengths.size at bound
    omega
  | aesGcm => change s.RIP.toNat = 0x30000000 + i at eqn; omega
  | hkdf => change s.RIP.toNat = 0x20000000 + i at eqn; omega

theorem MachineControl.gateAt {h s} (m : MachineControl h s) (active : selected s)
    (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000) : GateInstruction s :=
  (m.control active).resolve_right fun live => live.outside_gate active lo hi

theorem LiveCrypto.start {pre im e ret} (call : CryptoCall im e ret)
    (c : CertifiedInvocation im e ret) : LiveCrypto (pre ++ [e]) e.after :=
  ⟨pre, e, [], im, ret, rfl, call, c, .nil, by simp, c.ram, c.fuel, c.path, c.entry⟩

private noncomputable def entryLoc : Location := ⟨⟨Img.Fn.f_400000.fn, Img.place_f_400000⟩, 0, 0,
  Img.Fn.f_400000.b0 Img.place_f_400000⟩

private theorem locate_entry : locate 0x400000 = some entryLoc := by kernel_rfl

private theorem loaded_syscall {arg config choice s}
    (loaded : (Loader.load P Qemu.image arg config choice pid1).toOption = some s) :
    VM.SyscallSetup s := by
  cases h : Loader.load P Qemu.image arg config choice pid1 with
  | error e => simp [h, Except.toOption] at loaded
  | ok t =>
    obtain rfl : t = s := by simpa only [h, Except.toOption, Option.some.injEq] using loaded
    rw [VM.load_ok_eq_build h Qemu.image_static]
    exact VM.build_syscallSetup Qemu.image arg config choice pid1 none

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : MachineControl [] s := by
  have initial := boot_machine (img := Img.image) rfl loaded
  refine ⟨fun _ => initial.space, ?_, fun _ => initial.user, fun _ => initial.code, ?_, fun _ => .inl ?_,
    ScrubProgress.boot initial.entry (boot_pid1_process loaded).2, ImageLayout.boot loaded,
    DispatcherFrame.boot (bootContext initial.entry (boot_pid1_process loaded).2), PrivateWrites.boot loaded,
    PrivateBacking.boot loaded⟩
  · intro old cur first last x _
    cases Option.some.inj (first.symm.trans last)
    rfl
  · intro _
    unfold sBoot at loaded
    rw [Qemu.read_image] at loaded
    have ok := LinuxLemmas.loadInit_ok (LinuxLemmas.loadInit_ok_of_some loaded)
    exact loaded_syscall (by rw [ok]; rfl)
  · refine ⟨⟨entryLoc, by rw [initial.entry]; exact locate_entry, ?_⟩,
      fun i => (initial.ready i).readyMidRepAt, ?_⟩
    · intro t frame i
      have pc : t.RIP = s.RIP := frame.rip
      have entry := pc.trans initial.entry
      have a : Img.place_f_400000.pc Img.Fn.f_400000.code 0 = 0x400000 := rfl
      have b₁ : Img.place_f_400000.pc Img.Fn.f_400000.code 1 = 0x400003 := rfl
      have c : Img.place_f_400000.pc Img.Fn.f_400000.code 2 = 0x40000a := rfl
      simp [entryLoc, Img.Fn.f_400000.b0, guards, X86Proofs.Lift.Guard, a, b₁, c, attemptState, entry]
      apply X86Proofs.Lift.WriteGuard.writesOk_of_noMem
      intro component member addr
      change component ∈ [Component.reg 7, Component.rip] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact fun h => h
    · intro rep
      have clear := (initial.ready default).repeatClear
      rw [rep] at clear
      contradiction

end Control
end ProvableZdr.Gate.Proof
