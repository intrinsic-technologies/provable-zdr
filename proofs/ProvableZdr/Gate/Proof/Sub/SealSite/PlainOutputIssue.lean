import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputSetup

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open Census WriteCensus Sub.Kept Pid1Entries.Phase

inductive OutputCallArgs (pc : BitVec 64) (get : Syntax.Reg → BitVec 64) : Prop where
  | fd (ip : pc = 0x405778)
  | address (ip : pc = 0x40577b)
  | count (ip : pc = 0x40577e) (buf : get .rsi = get .rbp)
  | call (ip : pc ∈ [0x405781,0x4000c0,0x4000c3,0x4000c6,0x4000c9,0x4000ce])
      (buf : get .rsi = get .rbp) (count : get .rdx = get .r13)

/-- Both records passed by the read wrapper survive until the saved issuing context. -/
structure OutputIssue (used : Nat) (v : ThreadContext) : Prop where
  regs : DrainRegs used v.get
  args : OutputCallArgs v.RIP v.get

theorem OutputIssue.window {used en} (v : OutputIssue used (Pid1Prov.savedIssueContext en))
    (ip : (Pid1Prov.savedIssueContext en).RIP = 0x4000ce) :
    OutputWindow used (Engine.syscallArguments en.context).arg2.toNat (Engine.syscallArguments en.context).arg3.toNat := by
  have regs := v.regs.window
  cases v.args with
  | call _ buf count =>
    change OutputWindow used ((Pid1Prov.savedIssueContext en).get .rsi).toNat ((Pid1Prov.savedIssueContext en).get .rdx).toNat
    rwa [buf,count]
  | _ => simp_all

private theorem regs_of {n g g'} (reg : DrainRegs n g) (keep : ∀ r ∈ [.rbx,.rbp,.r13,.rsi,.rdx], g' r = g r) :
    DrainRegs n g' := reg.keep fun r m => keep r (by simp only [List.mem_cons,List.not_mem_nil,or_false] at m ⊢; grind)

set_option hygiene false in
local macro "output_prelude " spec:ident wr:ident : tactic => `(tactic|
  (obtain ⟨su,nxt,keep,same⟩ := plain_step $spec $wr (regs := [.rbx,.rbp,.r13,.rsi,.rdx])
    (by decide) inv sel ip run
   refine ⟨fun a _ => same a,?_⟩
   intro v hv
   cases here_selected su hv
   exact ⟨regs_of regs keep,.call (by change u.RIP ∈ _; rw [nxt.1]; decide)
     (by change u.regValue .rsi = u.regValue .rbp; rw [keep .rsi (by simp),keep .rbp (by simp)]; exact buf)
     (by change u.regValue .rdx = u.regValue .r13; rw [keep .rdx (by simp),keep .r13 (by simp)]; exact count)⟩))

/-- Carry the selected window through argument setup, CALL, wrapper instructions and SYSCALL. -/
theorem outputIssue_step {h s w i u es used}
    (inv : Invariant installed h s w) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (stage : OutputIssue used (ThreadContext.capture s)) :
    (∀ a, 0x447a98 ≤ a → Control.gateByte u a = Control.gateByte s a) ∧
      ∀ v, Here u v → OutputIssue used v := by
  obtain ⟨regs,args⟩ := stage
  change DrainRegs used s.regValue at regs
  change OutputCallArgs s.RIP s.regValue at args
  cases args with
  | fd ip =>
    obtain ⟨su,nxt,keep,same⟩ := plain_step F4011a0P18.step405778 W4011a0P18.write405778
      (regs := [.rbx,.rbp,.r13]) (by decide) inv sel ip run
    refine ⟨fun a _ => same a,?_⟩
    intro v hv; cases here_selected su hv
    exact ⟨regs.keep keep,.address nxt.1⟩
  | address ip =>
    obtain ⟨eff,su,keep,same⟩ := reg_step F4011a0P18.row40577b (d := .rsi) (fun _ => rfl)
      W4011a0P18.write40577b inv sel ip run
    refine ⟨fun a _ => same a,?_⟩
    intro v hv; cases here_selected su hv
    exact ⟨regs.keep (fun r m => keep r (by simp at m; rcases m with rfl | rfl | rfl <;> decide)),
      .count eff.rip ((show u.regValue .rsi = s.regValue .rbp from eff.writes).trans (keep .rbp (by decide)).symm)⟩
  | count ip buf =>
    obtain ⟨eff,su,keep,same⟩ := reg_step F4011a0P18.row40577e (d := .rdx) (fun _ => rfl)
      W4011a0P18.write40577e inv sel ip run
    refine ⟨fun a _ => same a,?_⟩
    intro v hv; cases here_selected su hv
    exact ⟨regs.keep (fun r m => keep r (by simp at m; rcases m with rfl | rfl | rfl <;> decide)),
      .call (by change u.RIP ∈ _; rw [show u.RIP = 0x405781 from eff.rip]; decide)
      ((keep .rsi (by decide)).trans (buf.trans (keep .rbp (by decide)).symm))
      ((show u.regValue .rdx = s.regValue .r13 from eff.writes).trans (keep .r13 (by decide)).symm)⟩
  | call pcs buf count =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at pcs
    rcases pcs with ip | ip | ip | ip | ip | ip
    · have sp : (s.regValue .rsp).toNat = 0x4479d0 := by
        rw [phaseRsp_eq inv.endpoint.refined.machine sel ip (.inl (by decide))]; rfl
      obtain ⟨su,nxt,keep,same⟩ := call_step F4011a0P18.step405781 W4011a0P18.write405781
        (regs := [.rbx,.rbp,.r13,.rsi,.rdx]) (by decide) inv sel ip run sp (by decide)
      refine ⟨fun a lo => same a (.inr (by omega)),?_⟩
      intro v hv; cases here_selected su hv
      exact ⟨regs_of regs keep,.call (by change u.RIP ∈ _; rw [nxt]; decide)
        ((keep .rsi (by simp)).trans (buf.trans (keep .rbp (by simp)).symm))
        ((keep .rdx (by simp)).trans (count.trans (keep .r13 (by simp)).symm))⟩
    · output_prelude F4000c0.step4000c0 W4000c0.write4000c0
    · output_prelude F4000c0.step4000c3 W4000c0.write4000c3
    · output_prelude F4000c0.step4000c6 W4000c0.write4000c6
    · output_prelude F4000c0.step4000c9 W4000c0.write4000c9
    · obtain ⟨en,pc,keep,same,only⟩ := issue_step F4000c0.step4000ce W4000c0.write4000ce
        (by decide +kernel) inv sel ip run
      refine ⟨fun a _ => same a,?_⟩
      intro v hv; cases only v hv
      exact ⟨regs.keep (fun r m => keep r (by simp at m; rcases m with rfl | rfl | rfl <;> decide)),
        .call (by rw [pc]; decide) ((keep .rsi (by decide)).trans (buf.trans (keep .rbp (by decide)).symm))
        ((keep .rdx (by decide)).trans (count.trans (keep .r13 (by decide)).symm))⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
