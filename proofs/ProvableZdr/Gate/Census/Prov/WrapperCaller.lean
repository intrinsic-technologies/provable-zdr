import ProvableZdr.Gate.Census.Prov.WrapperHistory
import ProvableZdr.Gate.Proof.MeasuredWrapperEntry
import ProvableZdr.Gate.Contracts.CallSetup.MeasuredAdjacency

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup

private def EntryText (pc : Nat) : Prop :=
  0x400000 < pc ∧ pc < 0x407000 ∧
  (∀ p ∈ (previousStart pc).toList, Qemu.image.byte (0x23000 + (p - 0x400000)) = 0xc3 ∨
    (p = 0x40000f ∧ pc = 0x400014)) ∧
  (∀ p ∈ gateDirectSources pc, gateCallLength p = some 5) ∧
  pc ∉ ReleasePC.repeatString ∧ pc ∉ indirectTargets ∧ savedContinuation pc = false ∧
  ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ pc

private instance (pc) : Decidable (EntryText pc) := by unfold EntryText; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem checked : Wrappers.blocks.all (fun b =>
    decide (b.1 = 0x4000ae ∨ EntryText (wrapperEntryPC b).toNat)) = true := by decide +kernel

/-- The wrapper entrance sees the caller's complete register file, with RSP
pointing to the CALL's newly pushed word. Its frame stays on top until issue. -/
def CallerAt (h : List Edge) (entry : BitVec 64) (ctx : ThreadContext) : Prop :=
  ∃ f, (callStack h).head? = some f ∧ f.length = 5 ∧
    f.edge.before.RIP.toNat ∈ gateDirectSources entry.toNat ∧ ctx.get .rsp = f.slot ∧
    ∀ r : X86.Syntax.Reg, r ≠ .rsp → ctx.get r = f.edge.before.regValue r

private theorem callerAtEntry {h s w ctx} {pc : BitVec 64} (text : EntryText pc.toNat)
    (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (vis : Control.scrubContext s = some ctx)
    (ip : ctx.RIP = pc) : CallerAt h pc ctx := by
  obtain ⟨lo,hi,previous,calls,single,indirect,saved,crypto⟩ := text
  have reach := inv.reached
  induction reach generalizing ctx w with
  | boot ok loaded =>
    have first := Control.bootContext (boot_machine (img := Img.image) rfl loaded).entry
      (boot_pid1_process loaded).2 ctx vis
    have initial : pc.toNat = 0x400000 := congrArg BitVec.toNat (ip.symm.trans first)
    omega
  | @snoc h s d u es _ step ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨cursor,source⟩ := inv.prefix h.length e (by simp [e])
    have prior : Invariant installed h s cursor := by simpa using source
    have mi := machines e (by simp [e])
    have atTarget : parentAt u pc := ⟨ctx,vis,ip⟩
    cases seen : parentInstruction e with
    | none =>
      obtain ⟨before,found,pos⟩ :=
        (privconst% ProvableZdr.Gate.Proof.MeasuredWrapperEntry ProvableZdr.Gate.Proof.wrapper_idle)
          prior mi step seen saved atTarget
      have same := idle_keeps_scrub Receive.pid1VisibleKept_closed prior mi step seen found
      obtain rfl := Option.some.inj (same.symm.trans vis)
      have earlier : PriorTransfers h := by
        intro pre a tail eq
        exact past (pre := pre) (post := tail ++ [e]) (by simp [eq,e])
      have old := ih prior earlier (fun a mem => machines a (List.mem_append_left _ mem)) found pos
      obtain ⟨f,head,rest⟩ := old
      refine ⟨f,?_,rest⟩
      change (callStack (h ++ [e])).head? = some f
      rw [callStack_snoc,Coverage.stackChange_of_peer seen]; exact head
    | some pred =>
      obtain ⟨i,run,sel,where_⟩ := parentInstruction_source seen
      change d = .run i at run
      change Control.selected s at sel
      subst d
      have origin : s.RIP.toNat ∈ gateDirectSources pc.toNat := by
        by_cases live : Control.LiveCrypto h s
        · rcases live_gate_arrival live step atTarget (Nat.le_of_lt lo) hi with quiet | ⟨_,_,_,_,_,call⟩
          · rw [quiet.1] at seen; contradiction
          · exact (crypto _ call.call rfl).elim
        have transfer := past (pre := h) (e := e) (post := []) rfl live
          (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) lo hi atTarget
        cases transfer with
        | idle quiet _ => rw [quiet] at seen; contradiction
        | next src ran _ adjacent falls =>
          rcases previous src.toNat (by simp [adjacent]) with ret | ⟨jmp,record⟩
          · exact (falls ret).elim
          · obtain ⟨_,_,_,loc⟩ := parentInstruction_source ran
            have skip := start_jump_skips_record prior.endpoint.refined.machine sel
              (loc.trans (BitVec.toNat_inj.mp jmp)) step
            exact (skip ((BitVec.toNat_inj.mp record : pc = 0x400014) ▸ atTarget)).elim
        | direct low high encoded => exact relative_source_listed low high (Nat.le_of_lt lo) hi encoded
        | repeated site => exact (single site).elim
        | indirect site => exact (indirect site).elim
        | continuation word => exact Bool.noConfusion (word.symm.trans saved)
      have length := calls _ origin
      have m := prior.endpoint.refined.machine
      have ord := ordinary_direct_call m sel length step
      obtain ⟨row,_,rowPC,size⟩ := gateCallSite_of_length length
      have entered := row.enter m sel rowPC step
      have tables := entered.2.2.2.1
      have cur := tables.project KernelData.current (fun _ _ => rfl)
      have task := tables.project (fun k => k.task? pid1) (fun _ _ => rfl)
      have on : Control.selected u := ⟨cur.trans sel.1, task ▸ sel.2⟩
      obtain rfl := Option.some.inj ((Control.activeContext on.1 on.2).symm.trans vis)
      have notStop : s.RIP.toNat ≠ 0x400083 := by
        intro eq
        rw [eq,show gateCallLength 0x400083 = none by decide +kernel] at length
        contradiction
      refine ⟨⟨⟨s,.run i,u,es⟩,5⟩, ?_,rfl,origin,entered.2.1,?_⟩
      · simp [callStack_snoc,stackChange,sel,ord,notStop,length,adjustStack]
      · intro r notSP
        have reg := row.register m sel rowPC step (BitVec.ofNat 5 r.fin.val)
        cases r <;> first | contradiction | exact reg (by decide)

/-- The phase-stack pivot is entered from one of gate_main's six direct CALLs
to record_phase. The immediately preceding unconditional jump skips this entry. -/
theorem recordCallerAtEntry {h s w ctx} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (vis : Control.scrubContext s = some ctx)
    (ip : ctx.RIP = 0x400014) : CallerAt h 0x400014 ctx :=
  callerAtEntry (by decide +kernel) inv past machines vis ip

private theorem entrancePrefix {h s w pc pre t start} (inv : Invariant installed h s w)
    (entry : WrapperEntrance h s pc pre t start) :
    (∃ v, Invariant installed pre t v) ∧ ∃ tail, h = pre ++ tail := by
  rcases entry.1 with ⟨rfl,rfl⟩ | ⟨e,tail,rfl,rfl⟩
  · exact ⟨⟨_,inv⟩,⟨[],(List.append_nil _).symm⟩⟩
  · obtain ⟨v,source⟩ := inv.prefix pre.length e (by simp)
    exact ⟨⟨v,by simpa using source⟩,⟨_,rfl⟩⟩

/-- At every wrapper entered by CALL the symbolic issue registers refer to
the actual top frame's caller. The pause loop has no wrapper CALL. -/
theorem callerAtIssue {b} (listed : b ∈ Wrappers.blocks) (called : b.1 ≠ 0x4000ae) {h s w}
    (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (on : Control.selected s) (ip : s.RIP.toNat = b.1) :
    ∃ start, CallerAt h (wrapperEntryPC b) start ∧
      Matches (b.2.foldl (fun rs op => op.apply rs) OperandValue.input) start.get s := by
  have text := (of_decide_eq_true (List.all_eq_true.mp checked _ listed)).resolve_left called
  obtain ⟨pre,t,start,entrance,stack,regs⟩ := registersAtIssueWithStack listed inv past machines on ip
  obtain ⟨⟨v,prior⟩,tail,split⟩ := entrancePrefix inv entrance
  have earlier : PriorTransfers pre := by
    intro front a rest eq
    exact past (pre := front) (post := rest ++ tail) (by simp [split,eq])
  obtain ⟨f,head,rest⟩ := callerAtEntry text prior earlier
    (fun a mem => machines a (split ▸ List.mem_append_left _ mem)) entrance.2.1 entrance.2.2
  exact ⟨start,⟨f,stack ▸ head,rest⟩,regs⟩

/-- Recover the source invariant and archived machine states before a live CALL. -/
theorem callerArchive {h s w f} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (member : f ∈ callStack h) :
    ∃ pre v, Invariant installed pre f.edge.before v ∧ PriorTransfers pre ∧
      (∀ e ∈ pre, MachineInv e.before) ∧ Control.selected f.edge.before := by
  obtain ⟨mem,_,_,on,_,_⟩ := callStack_origin member
  obtain ⟨pre,tail,split⟩ := List.append_of_mem mem
  obtain ⟨v,arch⟩ := inv.prefix pre.length f.edge (by simp [split])
  refine ⟨pre,v,by simpa [split] using arch,?_,?_,on⟩
  · intro front e rest eq
    exact past (pre := front) (post := rest ++ f.edge :: tail) (by simp [split,eq])
  · exact fun a mem => machines a (split ▸ List.mem_append_left _ mem)

end ProvableZdr.Gate.Proof.Census.Prov
