import ProvableZdr.Gate.Proof.Sub.SealSite.PlainKill

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census WriteCensus Sub.Kept Launch CryptoBridge X86Proofs.Lift

private theorem KNext.beforeWait {st mb h e}
    (selected : Control.selected e.after)
    (stage : KStage st mb e.after.RIP e.after.regValue (StatusFlags.ofRFLAGS e.after.RFLAGS).ZF
      (StatusFlags.ofRFLAGS e.after.RFLAGS).CF .k0) : KNext st mb .k0 h e :=
  KNext.sel selected fun _ => ⟨st, mb, .k0, stage, trivial, fun _ mon => mon⟩

set_option hygiene false in
local macro "fall_on " spec:ident " to " stage:ident : tactic => `(tactic|
  (obtain ⟨su, nxt, _⟩ := fall_at $spec (regs := []) (by decide) inv sel (ip_of ip) run
   exact KNext.beforeWait su ($stage (by rw [nxt]; decide))))

set_option hygiene false in
local macro "wait_regs " spec:ident : tactic => `(tactic|
  (obtain ⟨su, nxt, regs⟩ := fall_at $spec (regs := [.rsi, .rdi, .r13]) (by decide) inv sel (ip_of ip) run
   exact KNext.beforeWait su (.waitCall (by rw [nxt]; decide)
     ((regs .rsi (by simp)).trans statusPtr)
     ((regs .rdi (by simp)).trans (child.trans (regs .r13 (by simp)).symm)))))

/-- PID 1's own steps from its kill CALL up to its saved wait4. The wait carries the child's
PID in RDI and the address of the status slot in RSI. -/
theorem killW_ownBeforeWait (source : ReachedSource) {h s w u es i st mb}
    (inv : Invariant installed h s w) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (onRow : ∃ p ∈ KillW.live ++ KillW.anchors, onSpan h (ThreadContext.capture s) p)
    (stage : KStage st mb s.RIP s.regValue (StatusFlags.ofRFLAGS s.RFLAGS).ZF (StatusFlags.ofRFLAGS s.RFLAGS).CF .k0) :
    KNext st mb .k0 h ⟨s, .run i, u, es⟩ := by
  cases stage with
  | killCall ip =>
    obtain ⟨row, _, next⟩ := F4011a0P09.step403860 inv sel ip run
    exact KNext.beforeWait (selected_of_run sel row) (.killWrap (by rw [next.1]; decide))
  | killWrap pcs =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pcs
    rcases pcs with ip | ip | ip | ip | ip | ip | ip | ip
    · fall_on F400280.step400280 to KStage.killWrap
    · fall_on F400280.step400285 to KStage.killWrap
    · fall_on F400280.step400287 to KStage.killWrap
    · fall_on F400280.step40028a to KStage.killWrap
    · fall_on F400280.step40028d to KStage.killWrap
    · fall_on F400280.step400290 to KStage.killWrap
    · obtain ⟨entry, atPC, _, _, only⟩ := issue_step F400280.step400295 W400280.write400295
        (by decide +kernel) inv sel (ip_of ip) run
      intro v hv _
      cases only v hv
      exact ⟨st, mb, .k0, .killWrap (by rw [atPC]; decide), trivial, fun _ mon => mon⟩
    · have chain := chain_of_on (site := 0x403860) (by decide +kernel)
          (show (ThreadContext.capture s).RIP.toNat = 0x400297 from ip) onRow
      obtain ⟨su, nxt, _, _⟩ := ret_step source F400280.step400297 W400280.write400297
        (by decide +kernel) (regs := []) (by decide) (by decide +kernel) inv sel (ip_of ip) run chain
      exact KNext.beforeWait su (.afterKill (by rw [nxt]; decide))
  | afterKill pcs =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pcs
    rcases pcs with ip | ip | ip | ip | ip | ip | ip
    · fall_on F4011a0P09.step403865 to KStage.afterKill
    · obtain ⟨su, next, _, _⟩ := plain_step F4011a0P09.step403868 W4011a0P09.write403868
        (regs := []) (by decide) inv sel (ip_of ip) run
      rcases next.2.2.2.2 with jump | ⟨_, rflNext, fall, _⟩
      · exact KNext.beforeWait su (.afterKill (by rw [jump]; decide))
      · cases rflNext
        exact KNext.beforeWait su (.afterKill (by rw [fall]; decide))
    · fall_on F4011a0P10.step40386a to KStage.afterKill
    · obtain ⟨su, next, _, _⟩ := plain_step F4011a0P10.step40386e W4011a0P10.write40386e
        (regs := []) (by decide) inv sel (ip_of ip) run
      rcases next.2.2.2.2 with jump | ⟨_, rflNext, fall, _⟩
      · exact KNext.off su (congrArg BitVec.toNat jump) (by decide +kernel)
      · cases rflNext
        exact KNext.beforeWait su (.afterKill (by rw [fall]; decide))
    · fall_on F4011a0P10.step403874 to KStage.afterKill
    · fall_on F4011a0P10.step40387f to KStage.afterKill
    · have pc := ip_of ip
      obtain ⟨eff, su, _, _⟩ := reg_step F4011a0P10.row40388a (d := .rsi) (fun _ => rfl)
        W4011a0P10.write40388a inv sel pc run
      have addr : u.regValue .rsi = s.regValue .rsp + 0x1e0 := eff.writes
      rw [phaseRsp_eq inv.endpoint.refined.machine sel pc (.inl (by decide))] at addr
      exact KNext.beforeWait su (.waitArg eff.rip addr)
  | waitArg ip statusPtr =>
    obtain ⟨eff, su, regs, _⟩ := reg_step F4011a0P10.row403892 (d := .rdi) (fun _ => rfl)
      W4011a0P10.write403892 inv sel ip run
    exact KNext.beforeWait su (.waitCall (by rw [show u.RIP = 0x403895 from eff.rip]; decide)
      ((regs .rsi (by decide)).trans statusPtr)
      ((show u.regValue .rdi = s.regValue .r13 from eff.writes).trans (regs .r13 (by decide)).symm))
  | waitCall pcs statusPtr child =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pcs
    rcases pcs with ip | ip | ip | ip | ip | ip | ip
    · obtain ⟨row, _, next⟩ := F4011a0P10.step403895 inv sel (ip_of ip) run
      have regs := own_regs (r := regRow [.rsi, .rdi, .r13]) (pc := 0x403895) (by decide) inv sel ip run
      exact KNext.beforeWait (selected_of_run sel row) (.waitCall (by rw [next.1]; decide)
        ((regs .rsi (by simp [regRow])).trans statusPtr)
        ((regs .rdi (by simp [regRow])).trans (child.trans (regs .r13 (by simp [regRow])).symm)))
    · wait_regs F400260.step400260
    · wait_regs F400260.step400262
    · wait_regs F400260.step400265
    · wait_regs F400260.step400268
    · wait_regs F400260.step40026b
    · obtain ⟨entry, atPC, regs, _, only⟩ := issue_step F400260.step400270 W400260.write400270
        (by decide +kernel) inv sel (ip_of ip) run
      intro v hv _
      cases only v hv
      exact ⟨st, mb, .k0, .waitCall (by rw [atPC]; decide)
        ((regs .rsi (by decide)).trans statusPtr)
        ((regs .rdi (by decide)).trans (child.trans (regs .r13 (by decide)).symm)), trivial,
        fun _ mon => mon⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
