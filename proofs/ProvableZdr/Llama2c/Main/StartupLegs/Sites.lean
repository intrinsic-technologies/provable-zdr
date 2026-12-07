import ProvableZdr.Llama2c.Main.Startup.InstructionFetch
import ProvableZdr.Llama2c.Main.Startup.ConstructorCallback
import ProvableZdr.Llama2c.Main.Startup.StatusScope
import ProvableZdr.Llama2c.Main.RestrictedAtof
import ProvableZdr.Llama2c.Game.SiteIntervals
import ProvableZdr.Linux.Decode

namespace ProvableZdr.Llama2c.Composition.Startup

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main Concrete

/-- The four linked entries relevant to receipts and site obligations before parsing ends. -/
def outsideSites (pc : BitVec 64) : Bool :=
  pc != 0x40639d && pc != 0x406040 && pc != 0x406127 && pc != 0x401040

private def offsetsOutside (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all fun off =>
    outsideSites (e.place.base + BitVec.ofNat 64 off)

abbrev startupNames := Boot.prefixNames ++ ProvableZdr.Llama2c.Main.Startup.Status.Scope.names ++
  ProvableZdr.Llama2c.Main.Startup.Constructor.names ++ parserFns

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem tables : startupNames.all (fun f => (Img.image.entry f).any offsetsOutside) = true := by
  decide +kernel

/-- A running instruction in the four startup scopes is outside every public
    heap entry and the selected exit entry, including at a residual cursor. -/
theorem runningOutside {x : State Img.image} {tid t}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid t)
    (member : t.fn ∈ startupNames) : outsideSites (Machine.ThreadContext.capture x.machine).RIP = true := by
  have checked := List.all_eq_true.mp tables _ member
  cases found : Img.image.entry t.fn with
  | none => simp [found] at checked
  | some e =>
    change (Img.image.entry t.fn).any offsetsOutside = true at checked
    rw [found, Option.any_some] at checked
    let i := e.fn.code.firsts.get t.label + t.index
    have pc : Thread.pc Img.image t = some (e.place.pc e.fn.code i) := by
      simp only [Thread.pc,Thread.nextAddr,found,Option.map_some]
      rfl
    rw [Option.some.inj ((ProvableZdr.Llama2c.Main.Startup.Instruction.fetch ag run).1.symm.trans pc)]
    exact List.all_eq_true.mp checked _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ i))

/-- At a kernel prefix the cut's user-phase condition already excludes every site. -/
theorem pendingOutside {l : Launch} {s : KernelState} {t}
    (found : s.external.task? l.tid = some t) (phase : t.phase ≠ .user) (pc) : ¬AtPC l s pc := by
  rintro ⟨_,_,⟨task, lookup, user⟩,_⟩
  cases found.symm.trans lookup
  exact phase user

theorem noHeapAt {l ds} (h : outsideSites (Machine.ThreadContext.capture (atPrefix l ds)).RIP = true) :
    ¬ CallLegs.OrdinaryTravel.HeapEntry l ds := by
  rintro ⟨pc,n,atPC,request⟩
  rw [atPC.rip] at h
  simp only [outsideSites, Bool.and_eq_true, bne_iff_ne] at h
  rw [publicRequest,ite_eq_right h.1.1.1,ite_eq_right h.1.1.2,ite_eq_right h.1.2] at request
  cases request

theorem noSitesAt {l ds} (h : outsideSites (Machine.ThreadContext.capture (atPrefix l ds)).RIP = true) :
    SiteFacts l ds := by
  simp only [outsideSites, Bool.and_eq_true, bne_iff_ne] at h
  constructor
  · rintro pc atPC (rfl|rfl) <;> first | exact (h.1.1.1 atPC.rip).elim | exact (h.1.1.2 atPC.rip).elim
  · exact fun atPC => (h.2 atPC.rip).elim

end ProvableZdr.Llama2c.Composition.Startup
