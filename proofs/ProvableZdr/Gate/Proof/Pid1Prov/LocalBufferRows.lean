import ProvableZdr.Gate.Proof.Pid1Prov.LoopLocal
import ProvableZdr.Gate.Census.Rows.F400560
import ProvableZdr.Gate.Census.Rows.F400980P0
import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F4005f0

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov X86 X86.Syntax X86Proofs Receive

private theorem keepEffect {s u : KernelState} {r : Reg} {off : BitVec 64} {eff : X86Proofs.Effect}
    (old : s.regValue r = s.regValue .rsp + off) (holds : eff.Holds s u)
    (reg : Component.reg (BitVec.ofNat 5 r.fin.val) ∉ eff.components)
    (sp : Component.reg 4 ∉ eff.components) : u.regValue r = u.regValue .rsp + off := by
  have same := holds.agrees.agree (.reg (BitVec.ofNat 5 r.fin.val)) reg rfl
  have stack : u.regValue .rsp = s.regValue .rsp := holds.agrees.agree (.reg 4) sp rfl
  rw [stack,← old]
  cases r <;> exact same

private theorem keepBranch {h s i u es r off} (f : JumpForm) (m : Control.MachineControl h s)
    (sel : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000)
    (check : f.check s.RIP = true) (step : Engine.step P s (.run i) = .next u es)
    (old : s.regValue r = s.regValue .rsp + off) : u.regValue r = u.regValue .rsp + off := by
  have regs := (jumpForm_step_exact f m sel lo hi check step).2.2.1
  have same (q : Reg) : u.regValue q = s.regValue q := congrArg (fun arr => arr[q.fin.val]) regs
  rw [same r,same .rsp,old]

private def heartbeatPCs : List Nat :=
  [0x40059a,0x4005a0,0x4005a5,0x4005a8,0x4005ab,0x4005b0,0x4005b4]

/-- The caller's R14 keeps the stack-local address on every visit to this loop. -/
theorem heartbeatLocal {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (vis : Control.scrubContext s = some ctx) (atLoop : ctx.RIP.toNat ∈ heartbeatPCs) :
    ctx.get .r14 = ctx.get .rsp + 0x7 := by
  apply loopLocal_of_rows (sources := 0x400595 :: heartbeatPCs) (by decide)
    (by decide +kernel) _ inv src vis atLoop
  intro h t v i u es prior on source dest old run
  simp only [heartbeatPCs,List.mem_cons,List.not_mem_nil,or_false] at source
  rcases source with pc | pc | pc | pc | pc | pc | pc | pc
  · have eff := (F400560.row400595.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
    have sp : u.regValue .rsp = t.regValue .rsp := eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl
    rw [sp]; exact eff.writes
  · exact keepEffect (old (pc ▸ by decide))
      (F400560.row40059a.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F400560.row4005a0.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F400560.row4005a5.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F400560.row4005a8.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · have next := (F400560.step4005ab prior on (BitVec.toNat_inj.mp pc) run).2.2.1
    rw [next] at dest
    exact ((by decide : (0x4000c0 : Nat) ∉ heartbeatPCs) dest).elim
  · exact keepEffect (old (pc ▸ by decide))
      (F400560.row4005b0.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · apply keepBranch (.jcc8 4 0xea) prior.endpoint.refined.machine on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [show t.RIP = 0x4005b4 from BitVec.toNat_inj.mp pc]; decide +kernel) run (old (pc ▸ by decide))

private def markerEofPCs : List Nat :=
  [0x400a37,0x400a40,0x400a45,0x400a48,0x400a4b,0x400a50,0x400a54]

/-- The caller's RBX keeps the stack-local address on every visit to this loop. -/
theorem markerEofLocal {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (vis : Control.scrubContext s = some ctx) (atLoop : ctx.RIP.toNat ∈ markerEofPCs) :
    ctx.get .rbx = ctx.get .rsp + 0x8 := by
  apply loopLocal_of_rows (sources := 0x400a32 :: markerEofPCs) (by decide)
    (by decide +kernel) _ inv src vis atLoop
  intro h t v i u es prior on source dest old run
  simp only [markerEofPCs,List.mem_cons,List.not_mem_nil,or_false] at source
  rcases source with pc | pc | pc | pc | pc | pc | pc | pc
  · have eff := (F400980P0.row400a32.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
    have sp : u.regValue .rsp = t.regValue .rsp := eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl
    rw [sp]; exact eff.writes
  · exact keepEffect (old (pc ▸ by decide))
      (F400980P0.row400a37.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F400980P0.row400a40.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F400980P0.row400a45.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F400980P0.row400a48.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · have next := (F400980P0.step400a4b prior on (BitVec.toNat_inj.mp pc) run).2.2.1
    rw [next] at dest
    exact ((by decide : (0x4000c0 : Nat) ∉ markerEofPCs) dest).elim
  · exact keepEffect (old (pc ▸ by decide))
      (F400980P0.row400a50.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · apply keepBranch (.jcc8 4 0xea) prior.endpoint.refined.machine on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [show t.RIP = 0x400a54 from BitVec.toNat_inj.mp pc]; decide +kernel) run (old (pc ▸ by decide))

private def statusPCs : List Nat :=
  [0x4038cc,0x4038d1,0x4038d4,0x4038d7,0x4038dc,0x4038e0]

/-- The caller's R13 keeps the stack-local address on every visit to this loop. -/
theorem statusLocal {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (vis : Control.scrubContext s = some ctx) (atLoop : ctx.RIP.toNat ∈ statusPCs) :
    ctx.get .r13 = ctx.get .rsp + 0x1e0 := by
  apply loopLocal_of_rows (sources := 0x4038c4 :: statusPCs) (by decide)
    (by decide +kernel) _ inv src vis atLoop
  intro h t v i u es prior on source dest old run
  simp only [statusPCs,List.mem_cons,List.not_mem_nil,or_false] at source
  rcases source with pc | pc | pc | pc | pc | pc | pc
  · have eff := (F4011a0P10.row4038c4.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
    have sp : u.regValue .rsp = t.regValue .rsp := eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl
    rw [sp]; exact eff.writes
  · exact keepEffect (old (pc ▸ by decide))
      (F4011a0P10.row4038cc.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F4011a0P10.row4038d1.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F4011a0P10.row4038d4.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · have next := (F4011a0P10.step4038d7 prior on (BitVec.toNat_inj.mp pc) run).2.2.1
    rw [next] at dest
    exact ((by decide : (0x4000c0 : Nat) ∉ statusPCs) dest).elim
  · exact keepEffect (old (pc ▸ by decide))
      (F4011a0P10.row4038dc.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · apply keepBranch (.jcc8 4 0xea) prior.endpoint.refined.machine on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [show t.RIP = 0x4038e0 from BitVec.toNat_inj.mp pc]; decide +kernel) run (old (pc ▸ by decide))

private def discardPCs : List Nat :=
  [0x403942,0x403949,0x40394e,0x403951,0x403954,0x403959,0x40395d,0x40395f,
   0x403965,0x40396b,0x40396e,0x403974,0x40397c,0x40397f,0x403983,0x40398b]

/-- The caller's R13 keeps the stack-local address on every visit to this loop. -/
theorem discardLocal {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (vis : Control.scrubContext s = some ctx) (atLoop : ctx.RIP.toNat ∈ discardPCs) :
    ctx.get .r13 = ctx.get .rsp + 0x1e0 := by
  apply loopLocal_of_rows (sources := 0x40393a :: discardPCs) (by decide)
    (by decide +kernel) _ inv src vis atLoop
  intro h t v i u es prior on source dest old run
  simp only [discardPCs,List.mem_cons,List.not_mem_nil,or_false] at source
  rcases source with pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc
  · have eff := (F4011a0P10.row40393a.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
    have sp : u.regValue .rsp = t.regValue .rsp := eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl
    rw [sp]; exact eff.writes
  · exact keepEffect (old (pc ▸ by decide))
      (F4011a0P10.row403942.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F4011a0P10.row403949.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F4011a0P10.row40394e.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F4011a0P10.row403951.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · have next := (F4011a0P10.step403954 prior on (BitVec.toNat_inj.mp pc) run).2.2.1
    rw [next] at dest
    exact ((by decide : (0x4000c0 : Nat) ∉ discardPCs) dest).elim
  · exact keepEffect (old (pc ▸ by decide))
      (F4011a0P10.row403959.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · apply keepBranch (.jcc8 4 0xea) prior.endpoint.refined.machine on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [show t.RIP = 0x40395d from BitVec.toNat_inj.mp pc]; decide +kernel) run (old (pc ▸ by decide))
  · exact keepEffect (old (pc ▸ by decide))
      (F4011a0P10.row40395f.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · apply keepBranch (.jcc32 7 0x1e68) prior.endpoint.refined.machine on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [show t.RIP = 0x403965 from BitVec.toNat_inj.mp pc]; decide +kernel) run (old (pc ▸ by decide))
  · exact keepEffect (old (pc ▸ by decide))
      (F4011a0P10.row40396b.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · apply keepBranch (.jcc32 4 0x2376) prior.endpoint.refined.machine on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [show t.RIP = 0x40396e from BitVec.toNat_inj.mp pc]; decide +kernel) run (old (pc ▸ by decide))
  · exact keepEffect (old (pc ▸ by decide))
      (F4011a0P10.row403974.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F4011a0P10.row40397c.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F4011a0P10.row40397f.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F4011a0P10.row403983.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · apply keepBranch (.jmp8 0xbc) prior.endpoint.refined.machine on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [show t.RIP = 0x40398b from BitVec.toNat_inj.mp pc]; decide +kernel) run (old (pc ▸ by decide))

private def sleepPCs : List Nat :=
  [0x4008f0,0x400900,0x400905,0x400908,0x40090a,0x40090e,0x400910,0x400920,
   0x400923,0x400925,0x40092e,0x400937,0x400940,0x400949,0x40094b,0x40094e,
   0x400951,0x400956,0x40095a,0x40095c,0x400961,0x400966,0x40096b,0x400970]

/-- The caller's R14 keeps the stack-local address on every visit to this loop. -/
theorem sleepLocal {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (vis : Control.scrubContext s = some ctx) (atLoop : ctx.RIP.toNat ∈ sleepPCs) :
    ctx.get .r14 = ctx.get .rsp + 0x18 := by
  apply loopLocal_of_rows (sources := 0x4008eb :: sleepPCs) (by decide)
    (by decide +kernel) _ inv src vis atLoop
  intro h t v i u es prior on source dest old run
  simp only [sleepPCs,List.mem_cons,List.not_mem_nil,or_false] at source
  rcases source with pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc
  · have eff := (F4005f0.row4008eb.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
    have sp : u.regValue .rsp = t.regValue .rsp := eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl
    rw [sp]; exact eff.writes
  · apply keepBranch (.jmp8 0x18) prior.endpoint.refined.machine on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [show t.RIP = 0x4008f0 from BitVec.toNat_inj.mp pc]; decide +kernel) run (old (pc ▸ by decide))
  · have next := (F4005f0.step400900 prior on (BitVec.toNat_inj.mp pc) run).2.2.1
    rw [next] at dest
    exact ((by decide : (0x4003d0 : Nat) ∉ sleepPCs) dest).elim
  · exact keepEffect (old (pc ▸ by decide))
      (F4005f0.row400905.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · apply keepBranch (.jcc8 9 0xc9) prior.endpoint.refined.machine on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [show t.RIP = 0x400908 from BitVec.toNat_inj.mp pc]; decide +kernel) run (old (pc ▸ by decide))
  · exact keepEffect (old (pc ▸ by decide))
      (F4005f0.row40090a.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · apply keepBranch (.jcc8 5 0x15) prior.endpoint.refined.machine on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [show t.RIP = 0x40090e from BitVec.toNat_inj.mp pc]; decide +kernel) run (old (pc ▸ by decide))
  · apply keepBranch (.jmp8 0xc9) prior.endpoint.refined.machine on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [show t.RIP = 0x400910 from BitVec.toNat_inj.mp pc]; decide +kernel) run (old (pc ▸ by decide))
  · exact keepEffect (old (pc ▸ by decide))
      (F4005f0.row400920.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · apply keepBranch (.jcc8 4 0xdb) prior.endpoint.refined.machine on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [show t.RIP = 0x400923 from BitVec.toNat_inj.mp pc]; decide +kernel) run (old (pc ▸ by decide))
  · exact keepEffect (old (pc ▸ by decide))
      (F4005f0.row400925.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F4005f0.row40092e.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F4005f0.row400937.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F4005f0.row400940.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F4005f0.row400949.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F4005f0.row40094b.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F4005f0.row40094e.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · have next := (F4005f0.step400951 prior on (BitVec.toNat_inj.mp pc) run).2.2.1
    rw [next] at dest
    exact ((by decide : (0x400330 : Nat) ∉ sleepPCs) dest).elim
  · exact keepEffect (old (pc ▸ by decide))
      (F4005f0.row400956.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · apply keepBranch (.jcc8 5 0xc4) prior.endpoint.refined.machine on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [show t.RIP = 0x40095a from BitVec.toNat_inj.mp pc]; decide +kernel) run (old (pc ▸ by decide))
  · exact keepEffect (old (pc ▸ by decide))
      (F4005f0.row40095c.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F4005f0.row400961.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F4005f0.row400966.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact keepEffect (old (pc ▸ by decide))
      (F4005f0.row40096b.step prior.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · apply keepBranch (.jmp8 0xc5) prior.endpoint.refined.machine on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [show t.RIP = 0x400970 from BitVec.toNat_inj.mp pc]; decide +kernel) run (old (pc ▸ by decide))

end ProvableZdr.Gate.Proof.Pid1Prov
