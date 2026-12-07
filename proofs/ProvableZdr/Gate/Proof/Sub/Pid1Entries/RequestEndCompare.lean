import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestOperands
import ProvableZdr.Gate.Contracts.CallSetup.RecordHead
import ProvableZdr.Gate.Census.Rows.F4011a0P07

namespace ProvableZdr.Gate.Proof.Pid1Entries.Request
open Spec Spec.Gate LinuxUser X86 X86Proofs CallSetup Census CryptoBridge Sub.Kept
open Sub.Pid1OpenSites.Launch.Start (Seen)

set_option maxRecDepth 100000

private def comparison : InstructionPath :=
  ⟨fun j => ([0x4030e2,0x4030e6,0x4030ec,0x4030f0,0x4030f5,0x4030f8,0x4030fa,0x403100,0x403106] :
    List (BitVec 64)).getD j 0, 8⟩

private theorem incoming : NoExceptionalIncoming comparison :=
  NoExceptionalIncoming.of_rows (fun inv => reachedMachine inv) walkPremises.switch
    (by decide +kernel) (by decide +kernel)

private def EndMemory (s : KernelState) : Prop :=
  s.regValue .r14 = 0x4510c8 ∧ Seen s 0x4510c8 "END".toUTF8

private def Tag : Nat → KernelState → Prop
  | 0, _ => True
  | 1, s => (StatusFlags.ofRFLAGS s.RFLAGS).ZF = ((s.regValue .r13).setWidth 32 == 6)
  | n+2, s => s.RIP = comparison.pc (n+2) → (s.regValue .r13).setWidth 32 = 6

private def Packing : Nat → KernelState → Prop
  | 3, s => s.regValue .rcx = 0x4e45
  | 4, s => s.regValue .rcx = 0x4e45 ∧ s.regValue .rdx = 0x44
  | 5, s => s.regValue .rcx = 0x4e45 ∧ s.regValue .rdx = 0x440000
  | 6, s | 7, s => s.regValue .rdx = 0x444e45
  | 8, s => (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true
  | _, _ => True

private def ComparisonFacts (j : Nat) (s : KernelState) : Prop :=
  Tag j s ∧ (EndMemory s → Packing j s)

private theorem sameMemory {s u} (r14 : u.regValue .r14 = s.regValue .r14)
    (same : ∀ i < 3, Control.gateByte u (0x4510c8+i) = Control.gateByte s (0x4510c8+i))
    (mem : EndMemory u) : EndMemory s := by
  refine ⟨r14.symm.trans mem.1, fun i => ?_⟩
  exact (same i.val (show i.val < 3 from i.isLt)).symm.trans (mem.2 i)

private theorem endLow : ∀ k : Fin 2, "END".toUTF8.data.toList[k.val]'(by have := k.isLt; change k.val < 3; omega) =
      storedByte (0x4e45 : BitVec 16) k.val := by decide +kernel

private theorem bytes16 {h s} (m : Control.MachineControl h s) (sel : Control.selected s)
    (mem : EndMemory s) : memLoad s.external 0x4510c8 16 = 0x4e45 := by
  apply Sub.Pid1OpenSites.Launch.Start.memLoad_of_gateBytes m sel (by decide) (by decide) (by decide)
  intro i hi
  change i < 2 at hi
  exact (mem.2 ⟨i, by change i < 3; omega⟩).trans (congrArg some (endLow ⟨i,hi⟩))

private theorem byte8 {h s} (m : Control.MachineControl h s) (sel : Control.selected s)
    (mem : EndMemory s) : memLoad s.external 0x4510ca 8 = 0x44 := by
  apply Sub.Pid1OpenSites.Launch.Start.memLoad_of_gateBytes m sel (by decide) (by decide) (by decide)
  intro i hi
  obtain rfl : i = 0 := by change i < 1 at hi; omega
  exact mem.2 ⟨2, by decide⟩

private theorem fieldQuiet {j s u} (view : SameProcessView s u) (old : ComparisonFacts j s) :
    ComparisonFacts j u := by
  have regs := Receive.register_view view
  have flags : u.RFLAGS = s.RFLAGS := (congrArg (fun t : KernelState => t.RFLAGS) view.cpu).trans rfl
  have rip : u.RIP = s.RIP := (congrArg (fun t : KernelState => t.RIP) view.cpu).trans rfl
  have memory := sameMemory (regs .r14) (fun i _ => by
    simp only [Control.gateByte, KernelData.task?, KernelData.space?, view.tasks, view.spaces, view.backing])
  obtain ⟨kind, pack⟩ := old
  constructor
  · match j with
    | 0 => trivial
    | 1 | _+2 => simpa only [Tag,flags,rip,regs] using kind
  · intro mem
    have known := pack (memory mem)
    match j with
    | 0 | 1 | 2 | _+9 => trivial
    | 3 | 4 | 5 | 6 | 7 | 8 => simpa only [Packing,flags,regs] using known

private def writes (j : Nat) : List Syntax.Reg :=
  ([[],[],[.rcx],[.rdx],[.rdx],[.rdx],[.rdx],[]] : List (List Syntax.Reg)).getD j []

private theorem writesAt : ∀ j : Fin comparison.steps, regsAt (comparison.pc j).toNat = some (writes j) := by
  decide +kernel

private theorem fieldStep (j : Fin comparison.steps) {h s w i u es}
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = comparison.pc j)
    (old : ComparisonFacts j s) (run : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ ComparisonFacts (j.val+1) u := by
  have m := inv.endpoint.refined.machine
  have kept := Sub.Pid1OpenSites.Launch.Start.keptAt (writesAt j) inv sel ip run
  have constant : ∀ j : Fin comparison.steps, Syntax.Reg.r13 ∉ writes j ∧ Syntax.Reg.r14 ∉ writes j := by decide
  have tag := kept .r13 (constant j).1
  have source (spec : WriteCensus.WriteSpec (comparison.pc j) .none) : EndMemory u → EndMemory s :=
    sameMemory (kept .r14 (constant j).2) (fun i _ =>
      Sub.Pid1OpenSites.Launch.Start.unwritten spec inv sel ip run _)
  have carried {n} (eq : j.val = n+2) (oldTag : Tag j s) : Tag (j.val+1) u := by
    rw [eq] at oldTag ip ⊢
    intro _
    rw [tag]
    exact oldTag ip
  match j with
  | ⟨0,_⟩ =>
    have eff := (F4011a0P07.row4030e2.step m sel ip run).1
    refine ⟨kernelTables_of_effect eff, ?_, fun _ => trivial⟩
    have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .r13).setWidth 32) (6 : BitVec 32)).ZF := eff.flags.2.2.2.1
    change _ = ((u.regValue .r13).setWidth 32 == 6)
    rw [z,tag,Sub.Pid1OpenSites.Launch.Start.cmp_zf]
  | ⟨1,_⟩ =>
    have ⟨ext,_,_,_,_,dir⟩ := Launch.jcc32_exact_step (pc := 0x4030e6) 5 0x26f8 m sel ip
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
    refine ⟨by unfold KernelTables; rw [ext], fun pos => ?_, fun _ => trivial⟩
    obtain ⟨_,taken⟩ | ⟨cond,_⟩ := dir
    · exact absurd (taken.symm.trans pos) (by decide)
    · change (!(StatusFlags.ofRFLAGS s.RFLAGS).ZF) = false at cond
      have z : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = ((s.regValue .r13).setWidth 32 == 6) := old.1
      rw [tag]
      simpa [z] using cond
  | ⟨2,_⟩ =>
    have eff := (F4011a0P07.row4030ec.step m sel ip run).1
    refine ⟨kernelTables_of_effect eff, carried rfl old.1, fun mem => ?_⟩
    have data := source WriteCensus.W4011a0P07.write4030ec mem
    have out : u.regValue .rcx = ((memLoad s.external (s.regValue .r14 + 0) 16).setWidth 32).setWidth 64 := eff.writes
    change u.regValue .rcx = 0x4e45
    rw [out,data.1,show (0x4510c8 : BitVec 64) + 0 = 0x4510c8 by decide,bytes16 m sel data]; decide
  | ⟨3,_⟩ =>
    have eff := (F4011a0P07.row4030f0.step m sel ip run).1
    refine ⟨kernelTables_of_effect eff, carried rfl old.1, fun mem => ?_⟩
    have data := source WriteCensus.W4011a0P07.write4030f0 mem
    have out : u.regValue .rdx = ((memLoad s.external (s.regValue .r14 + (2 : BitVec 8).signExtend 64) 8).setWidth 32).setWidth 64 := eff.writes
    refine ⟨(kept .rcx (by change _ ∉ [Syntax.Reg.rdx]; decide)).trans (old.2 data), ?_⟩
    rw [out,data.1,show (0x4510c8 : BitVec 64) + (2 : BitVec 8).signExtend 64 = 0x4510ca by decide,
      byte8 m sel data]; decide
  | ⟨4,_⟩ =>
    have eff := (F4011a0P07.row4030f5.step m sel ip run).1
    refine ⟨kernelTables_of_effect eff, carried rfl old.1, fun mem => ?_⟩
    obtain ⟨cx, dx⟩ := old.2 (source WriteCensus.W4011a0P07.write4030f5 mem)
    have out : u.regValue .rdx = ((s.regValue .rdx).setWidth 32 <<< shiftCount 32 (UInt8.toBitVec 16)).setWidth 64 := eff.writes
    refine ⟨(kept .rcx (by change _ ∉ [Syntax.Reg.rdx]; decide)).trans cx, ?_⟩
    rw [out,dx]; decide
  | ⟨5,_⟩ =>
    have eff := (F4011a0P07.row4030f8.step m sel ip run).1
    refine ⟨kernelTables_of_effect eff, carried rfl old.1, fun mem => ?_⟩
    obtain ⟨cx, dx⟩ := old.2 (source WriteCensus.W4011a0P07.write4030f8 mem)
    have out : u.regValue .rdx = ((s.regValue .rdx).setWidth 32 ||| (s.regValue .rcx).setWidth 32).setWidth 64 := eff.writes
    change u.regValue .rdx = _
    rw [out,dx,cx]; decide
  | ⟨6,_⟩ =>
    have eff := (F4011a0P07.row4030fa.step m sel ip run).1
    refine ⟨kernelTables_of_effect eff, carried rfl old.1, fun mem => ?_⟩
    have dx : s.regValue .rdx = 0x444e45 := old.2 (source WriteCensus.W4011a0P07.write4030fa mem)
    have out : u.regValue .rdx = ((s.regValue .rdx).setWidth 32 &&& 0xffffff).setWidth 64 := eff.writes
    change u.regValue .rdx = _
    rw [out,dx]; decide
  | ⟨7,_⟩ =>
    have eff := (F4011a0P07.row403100.step m sel ip run).1
    refine ⟨kernelTables_of_effect eff, carried rfl old.1, fun mem => ?_⟩
    have dx : s.regValue .rdx = 0x444e45 := old.2 (source WriteCensus.W4011a0P07.write403100 mem)
    have fl : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rdx).setWidth 32) (0x444e45 : BitVec 32)).ZF := eff.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true
    rw [fl,dx]; decide
  | ⟨j+8, over⟩ => change j+8 < 8 at over; omega

/-- Reaching the last comparison selects tag six. Its JNE is untaken for an actual END plaintext. -/
theorem endFlags {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x403106) : (s.regValue .r13).setWidth 32 = 6 ∧
    (s.regValue .r14 = 0x4510c8 → bytesAt s 0x4510c8 "END".toUTF8 →
      (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true) := by
  have result := (field_of_path_steps incoming 0 ComparisonFacts (by decide +kernel) fieldQuiet
    (fun j _ {_ _ _ _ _ _} prior active ip prev st => fieldStep j prior active ip (by
      by_cases zero : j.val = 0
      · rw [zero]; exact ⟨trivial,fun _ => trivial⟩
      · exact prev (by omega)) st) inv (k := 8) (by decide) (by decide)
    ⟨_,Control.activeContext sel.1 sel.2,pc⟩).2
  exact ⟨result.1 pc, fun ptr bytes => result.2 ⟨ptr,
    Sub.Pid1OpenSites.Launch.Start.seen_of_bytesAt inv.endpoint.refined.machine sel bytes⟩⟩

end ProvableZdr.Gate.Proof.Pid1Entries.Request
