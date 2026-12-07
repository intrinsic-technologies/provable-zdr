import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.StartWalk.Proto
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.ConnectHeartbeatWalk.HbB
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R400980P0

namespace ProvableZdr.Gate.Proof.Boot.W1
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup Census X86Proofs
open Sub.Kept.RegRows.R400980P0

variable {h : List Edge} {w : Cursor} {s u : KernelState} {i : StepInputs} {es : List Event}
variable (inv : Invariant installed h s w) (mi : MachineInv s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (chain : callers h = [0x40000a])
    (row : mainRow h s (ThreadContext.capture s))

include inv mi active step chain row

theorem step_ace (pc : s.RIP.toNat = 0x400ace) : Pid1Positions (bootRow (h ++ [⟨s,.run i,u,es⟩]) u) u := by
  have ip : s.RIP = 0x400ace := BitVec.eq_of_toNat_eq pc
  obtain ⟨r, ⟨_, keep⟩, rip, _⟩ := F400980P0.step400ace inv active ip step
  have regs := reg400ace inv active pc step
  have mv := moves inv mi active step
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (s.regValue .rax) 1).ZF :=
    (F400980P0.row400ace.step inv.endpoint.refined.machine active ip step).1.flags.2.2.2.1
  refine Pid1Positions.of_selected (selected_of_runRow r active) ?_
  rw [bootRow_main ((callers_keep keep).trans chain)]
  dsimp only [mainRow] at row ⊢
  rw [capture_rip, pc] at row
  rw [show (ThreadContext.capture u).RIP.toNat = 0x400ad2 from congrArg BitVec.toNat rip]
  rowsimp at row
  rowsimp
  simp only [reg32, capture_get, regs .rdx (by decide), regs .rax (by decide)] at row ⊢
  exact ⟨fun ok => mv.sessionAt (row ok), W2.cmp_branch4 zf⟩

theorem step_ad2 (pc : s.RIP.toNat = 0x400ad2) : Pid1Positions (bootRow (h ++ [⟨s,.run i,u,es⟩]) u) u := by
  have ip : s.RIP = 0x400ad2 := BitVec.eq_of_toNat_eq pc
  obtain ⟨r, ⟨_, keep⟩, _⟩ := F400980P0.step400ad2 inv active ip step
  have sel := selected_of_runRow r active
  have c' := (callers_keep keep).trans chain
  obtain ⟨_, gpr, _, rip⟩ := Sub.MTruncate.jcc32_exec (cc := 4) (d := 0xfffffece) (T := 0x4009a6)
    (F := 0x400ad8) inv.endpoint.refined.machine active ip (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) step
  by_cases cond : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = true
  · rw [if_pos cond] at rip
    exact target_plain (l := 0) sel c' rip (by decide) trivial
  · rw [if_neg cond] at rip
    refine Pid1Positions.of_selected sel ?_
    rw [bootRow_main c']
    dsimp only [mainRow] at row ⊢
    rw [capture_rip, pc] at row
    rw [show (ThreadContext.capture u).RIP.toNat = 0x400ad8 from congrArg BitVec.toNat rip]
    rowsimp at row
    rowsimp
    have present := (moves inv mi active step).sessionAt (row.1 (fun eq => cond (row.2.mpr eq)))
    simpa only [reg32, capture_get, Sub.MTruncate.reg_of_gpr gpr] using present

theorem step_ad8 (pc : s.RIP.toNat = 0x400ad8) : Pid1Positions (bootRow (h ++ [⟨s,.run i,u,es⟩]) u) u := by
  have ip : s.RIP = 0x400ad8 := BitVec.eq_of_toNat_eq pc
  obtain ⟨r, ⟨_, keep⟩, rip, _⟩ := F400980P0.step400ad8 inv active ip step
  have fd : u.regValue .r15 = s.regValue .rdx :=
    (F400980P0.row400ad8.step inv.endpoint.refined.machine active ip step).1.writes
  refine Pid1Positions.of_selected (selected_of_runRow r active) ?_
  rw [bootRow_main ((callers_keep keep).trans chain)]
  dsimp only [mainRow] at row ⊢
  rw [capture_rip, pc] at row
  rw [show (ThreadContext.capture u).RIP.toNat = 0x400adb from congrArg BitVec.toNat rip]
  rowsimp at row
  rowsimp
  simpa only [reg32, capture_get, fd] using (moves inv mi active step).sessionAt row

omit inv mi active step chain row in
private theorem storeRow {g : List Edge} {v : KernelState} {ctx : ThreadContext}
    (low : 0x400ad8 < ctx.RIP.toNat) (high : ctx.RIP.toNat ≤ 0x400b56) :
    mainRow g v ctx ↔ SessionAt g v (reg32 ctx .r15) := by
  unfold mainRow
  repeat' first | rw [if_neg (by omega)] | rw [if_pos (by omega)]
  exact and_iff_right high

def sessionStores : List Nat :=
  [0x400adb,0x400ae2,0x400ae9,0x400af4,0x400aff,0x400b0a,0x400b15,0x400b20,0x400b2a,0x400b35,0x400b40,0x400b4b]

theorem step_sessionStore (pc : s.RIP.toNat ∈ sessionStores) :
    Pid1Positions (bootRow (h ++ [⟨s,.run i,u,es⟩]) u) u := by
  have piece (a b : BitVec 64) (atPC : s.RIP.toNat = a.toNat)
      (source : 0x400ad8 < a.toNat ∧ a.toNat ≤ 0x400b56)
      (dest : 0x400ad8 < b.toNat ∧ b.toNat ≤ 0x400b56)
      (spec : StepSpec a (.ord .keep (.fall b))) (regs : Sub.Kept.RegSpec a.toNat []) :
      Pid1Positions (bootRow (h ++ [⟨s,.run i,u,es⟩]) u) u := by
    obtain ⟨r, ⟨_, keep⟩, rip, _⟩ := spec inv active (BitVec.eq_of_toNat_eq atPC) step
    refine Pid1Positions.of_selected (selected_of_runRow r active) ?_
    rw [bootRow_main ((callers_keep keep).trans chain)]
    apply (storeRow (by rw [capture_rip,rip]; exact dest.1) (by rw [capture_rip,rip]; exact dest.2)).mpr
    have old := (storeRow (by rw [capture_rip,atPC]; exact source.1)
      (by rw [capture_rip,atPC]; exact source.2)).mp row
    have fd := regs inv active atPC step .r15 (by decide)
    simpa only [reg32, capture_get, fd] using (moves inv mi active step).sessionAt old
  simp only [sessionStores,List.mem_cons,List.mem_nil_iff,or_false] at pc
  rcases pc with p | p | p | p | p | p | p | p | p | p | p | p
  · exact piece 0x400adb 0x400ae2 p (by decide) (by decide) F400980P0.step400adb reg400adb
  · exact piece 0x400ae2 0x400ae9 p (by decide) (by decide) F400980P0.step400ae2 reg400ae2
  · exact piece 0x400ae9 0x400af4 p (by decide) (by decide) F400980P0.step400ae9 reg400ae9
  · exact piece 0x400af4 0x400aff p (by decide) (by decide) F400980P0.step400af4 reg400af4
  · exact piece 0x400aff 0x400b0a p (by decide) (by decide) F400980P0.step400aff reg400aff
  · exact piece 0x400b0a 0x400b15 p (by decide) (by decide) F400980P0.step400b0a reg400b0a
  · exact piece 0x400b15 0x400b20 p (by decide) (by decide) F400980P0.step400b15 reg400b15
  · exact piece 0x400b20 0x400b2a p (by decide) (by decide) F400980P0.step400b20 reg400b20
  · exact piece 0x400b2a 0x400b35 p (by decide) (by decide) F400980P0.step400b2a reg400b2a
  · exact piece 0x400b35 0x400b40 p (by decide) (by decide) F400980P0.step400b35 reg400b35
  · exact piece 0x400b40 0x400b4b p (by decide) (by decide) F400980P0.step400b40 reg400b40
  · exact piece 0x400b4b 0x400b56 p (by decide) (by decide) F400980P0.step400b4b reg400b4b

end ProvableZdr.Gate.Proof.Boot.W1
