import ProvableZdr.Gate.Contracts.CallSetup.PublicSessionRows

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Census

private abbrev inResultBlock (pc : Nat) : Prop := 0x40228d ≤ pc ∧ pc ≤ 0x402528

private def resultPC (pc : BitVec 64) : Bool := decide (0x40228d ≤ pc.toNat ∧ pc.toNat ≤ 0x402528)

set_option maxRecDepth 32768 in
private theorem predecessors : All.allEntries.all (fun r =>
    !(rowTargets r.1 r.2).any resultPC || (resultPC r.1 && publicSessionSources.contains r.1)) = true := by
  decide +kernel

private theorem reachedSource {row target} (member : row ∈ All.allEntries)
    (dest : target ∈ rowTargets row.1 row.2) (band : inResultBlock target.toNat) :
    inResultBlock row.1.toNat ∧ row.1 ∈ publicSessionSources := by
  have hit : (rowTargets row.1 row.2).any resultPC = true :=
    List.any_eq_true.mpr ⟨target,dest,by exact decide_eq_true band⟩
  have check := List.all_eq_true.mp predecessors row member
  simpa only [hit,Bool.not_true,Bool.false_or,Bool.and_eq_true,resultPC,decide_eq_true_eq,
    List.contains_iff_mem] using check

/-- Only the ECDH frame has its hardware continuation in the result block. -/
private theorem frameInResult {h f} (member : f ∈ callStack h)
    (inside : inResultBlock f.continuation.toNat) : f.continuation = 0x40228d := by
  obtain ⟨_,_,_,_,_,len⟩ := callStack_origin member
  obtain ⟨row,listed,atRow,size⟩ := gateCallSite_of_length len
  let pc (r : GateCallSite) := (r.pc.add (BitVec.ofNat 64 r.form.length)).toNat
  have checked : gateCallSites.all (fun r => !decide (inResultBlock (pc r)) || pc r == 0x40228d) = true := by
    decide +kernel
  have cont : f.continuation.toNat = pc row := by simp only [CallFrame.continuation,atRow,←size,pc]
  have atResult := List.all_eq_true.mp checked row listed
  rw [cont] at inside
  rw [decide_eq_true inside] at atResult
  exact BitVec.toNat_inj.mp (cont.trans (beq_iff_eq.mp atResult))

private theorem publicR15Visible (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (base : Receive.LoadSession) (sb : SwitchBounds)
    (handlers : Pid1HandlerPremises) {h s w} (frames : FramesAt h) (inv : Invariant installed h s w) :
    ∀ ctx, Control.scrubContext s = some ctx → inResultBlock ctx.RIP.toNat → ctx.get .r15 = 0x451040 := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot ok loaded =>
    intro ctx found band
    have entry := (boot_machine (img := Img.image) rfl loaded).entry
    have ip := Control.bootContext entry (boot_pid1_process loaded).2 ctx found
    rw [ip] at band
    exact False.elim (by exact (by decide : ¬ inResultBlock 0x400000) band)
  | @snoc hist src d u es _ step ih =>
    intro ctx seen band
    let e : Edge := ⟨src,d,u,es⟩
    obtain ⟨v,arch⟩ := inv.prefix hist.length e (by simp [e])
    have prior : Invariant installed hist src v := by simpa only [List.take_left] using arch
    by_cases own : ∃ i, d = .run i ∧ Control.selected src
    · obtain ⟨i,rfl,active⟩ := own
      have arrived : parentAt u ctx.RIP := ⟨ctx,seen,rfl⟩
      rcases prior.endpoint.refined.machine.control active with gate | live
      · rcases gateSourceProperty_or_return sb (fun ip => inResultBlock ip.toNat ∧ ip ∈ publicSessionSources)
            prior gate active step arrived (fun _ mem hit => reachedSource mem hit band) with ⟨inside,site⟩ | ⟨ret,word⟩
        · obtain ⟨tables,keep⟩ := publicSource_keepsR15 prior.endpoint.refined.machine active site step
          have act : Control.selected u := by unfold Control.selected; rw [tables]; exact active
          obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext act.1 act.2))
          exact keep.trans (ih frames.prefix prior _ (Control.activeContext active.1 active.2) inside)
        · obtain ⟨f,older,head,top,saved⟩ := frames (pre := hist) (e := ⟨src,.run i,u,es⟩) (tail := []) rfl active ret
          have member : f ∈ callStack hist := head ▸ List.mem_cons_self
          have landing := (saved.stackTop_eq active top).symm.trans word
          have pc := landing.symm.trans (frameInResult member (landing ▸ band))
          rw [pc] at arrived
          exact (gateRet_not_cryptoContinuation (pc := 0x402288) (dst := 0x1067c0) prior active ret step
            arrived head top saved (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide)).elim
      · have act := (LiveCryptoDF.liveCrypto_step_stack prior live active step).2.2.1
        obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext act.1 act.2))
        change inResultBlock u.RIP.toNat at band
        obtain ⟨pre,call,tail,im,ret,v,split,before,issued,back,_,callee⟩ :=
          cryptoReturnHistory live active.1 step inv (by have := band.1; omega) (by have := band.2; omega)
        have table : ∀ row ∈ ReleasePC.cryptoCalls, 0x40228d ≤ row.2.2 ∧ row.2.2 ≤ 0x402528 →
            row.1 = 0x402288 := by decide +kernel
        have callPC : call.before.RIP = 0x402288 := BitVec.toNat_inj.mp (table _ issued.call (back ▸ band))
        have fr : FramesAt (pre ++ call :: tail) := split ▸ (show FramesAt hist from frames.prefix)
        exact (callee .r15 (by decide)).trans (agreementCallerR15 cover (@FramesAt.prefix pre _ fr)
          (fun _ earlier old sel pos => agreementSession_at rmi cover base sb handlers earlier old sel pos)
          before (CallSetup.active issued) callPC)
    · have kept := (nonPid1Frame_step handlers prior (rmi prior) step (fun i eq active => own ⟨i,eq,active⟩)).1
      rcases kept.visible ctx seen with same | ⟨task,entry,val,found,held,rfl⟩
      · exact ih frames.prefix prior ctx same band
      · obtain ⟨site,ret,regs,_,_⟩ := Coverage.MeasuredEntry.of_carries ((rmi prior).pid1Ctx.2 task found) held
        change inResultBlock entry.returnPoint.rip.toNat at band
        rw [ret] at band
        have sys : syscallPCs.all (fun p => !decide (inResultBlock (p.add 2).toNat)) = true := by decide +kernel
        have excluded := List.all_eq_true.mp sys site regs.site
        rw [decide_eq_true band] at excluded
        contradiction

/-- R15 at the second public-key setup is the session scalar address assigned
before ECDH and preserved through its actual return and both result branches. -/
theorem publicSession_at (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (base : Receive.LoadSession) (sb : SwitchBounds)
    (handlers : Pid1HandlerPremises) {h s w} (frames : FramesAt h) (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x402528) : s.regValue .r15 = 0x451040 :=
  publicR15Visible rmi cover base sb handlers frames inv _ (Control.activeContext sel.1 sel.2)
    (by change inResultBlock s.RIP.toNat; rw [pc]; decide)


private theorem publicR15Visible_when {Q : List Edge → Prop} (L : LateFacts Q) (base : SessionWhen Q)
    (handlers : Pid1HandlerPremises) {h s w} (q : Q h) (frames : FramesAt h) (inv : Invariant installed h s w) :
    ∀ ctx, Control.scrubContext s = some ctx → inResultBlock ctx.RIP.toNat → ctx.get .r15 = 0x451040 := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot ok loaded =>
    intro ctx found band
    have entry := (boot_machine (img := Img.image) rfl loaded).entry
    have ip := Control.bootContext entry (boot_pid1_process loaded).2 ctx found
    rw [ip] at band
    exact False.elim (by exact (by decide : ¬ inResultBlock 0x400000) band)
  | @snoc hist src d u es _ step ih =>
    intro ctx seen band
    let e : Edge := ⟨src,d,u,es⟩
    obtain ⟨v,arch⟩ := inv.prefix hist.length e (by simp [e])
    have prior : Invariant installed hist src v := by simpa only [List.take_left] using arch
    by_cases own : ∃ i, d = .run i ∧ Control.selected src
    · obtain ⟨i,rfl,active⟩ := own
      have arrived : parentAt u ctx.RIP := ⟨ctx,seen,rfl⟩
      rcases prior.endpoint.refined.machine.control active with gate | live
      · rcases gateSourceProperty_or_return_at (fun ip => inResultBlock ip.toNat ∧ ip ∈ publicSessionSources)
            (L.bound (L.trunc q) prior active) prior gate active step arrived (fun _ mem hit => reachedSource mem hit band) with ⟨inside,site⟩ | ⟨ret,word⟩
        · obtain ⟨tables,keep⟩ := publicSource_keepsR15 prior.endpoint.refined.machine active site step
          have act : Control.selected u := by unfold Control.selected; rw [tables]; exact active
          obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext act.1 act.2))
          exact keep.trans (ih (L.trunc q) frames.prefix prior _ (Control.activeContext active.1 active.2) inside)
        · obtain ⟨f,older,head,top,saved⟩ := frames (pre := hist) (e := ⟨src,.run i,u,es⟩) (tail := []) rfl active ret
          have member : f ∈ callStack hist := head ▸ List.mem_cons_self
          have landing := (saved.stackTop_eq active top).symm.trans word
          have pc := landing.symm.trans (frameInResult member (landing ▸ band))
          rw [pc] at arrived
          exact (gateRet_not_cryptoContinuation (pc := 0x402288) (dst := 0x1067c0) prior active ret step
            arrived head top saved (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide)).elim
      · have act := (LiveCryptoDF.liveCrypto_step_stack prior live active step).2.2.1
        obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext act.1 act.2))
        change inResultBlock u.RIP.toNat at band
        obtain ⟨pre,call,tail,im,ret,v,split,before,issued,back,_,callee⟩ :=
          cryptoReturnHistory live active.1 step inv (by have := band.1; omega) (by have := band.2; omega)
        have table : ∀ row ∈ ReleasePC.cryptoCalls, 0x40228d ≤ row.2.2 ∧ row.2.2 ≤ 0x402528 →
            row.1 = 0x402288 := by decide +kernel
        have callPC : call.before.RIP = 0x402288 := BitVec.toNat_inj.mp (table _ issued.call (back ▸ band))
        have fr : FramesAt (pre ++ call :: tail) := split ▸ (show FramesAt hist from frames.prefix)
        exact (callee .r15 (by decide)).trans (agreementCallerR15_when L (L.cut (L.trunc q) split) (@FramesAt.prefix pre _ fr)
          (fun _ qe earlier old sel pos => agreementSession_at_when L base handlers qe earlier old sel pos)
          before (CallSetup.active issued) callPC)
    · have kept := (nonPid1Frame_step handlers prior (PastFacts.last (e := e) (L.past q)) step (fun i eq active => own ⟨i,eq,active⟩)).1
      rcases kept.visible ctx seen with same | ⟨task,entry,val,found,held,rfl⟩
      · exact ih (L.trunc q) frames.prefix prior ctx same band
      · obtain ⟨site,ret,regs,_,_⟩ := Coverage.MeasuredEntry.of_carries ((PastFacts.last (e := e) (L.past q)).pid1Ctx.2 task found) held
        change inResultBlock entry.returnPoint.rip.toNat at band
        rw [ret] at band
        have sys : syscallPCs.all (fun p => !decide (inResultBlock (p.add 2).toNat)) = true := by decide +kernel
        have excluded := List.all_eq_true.mp sys site regs.site
        rw [decide_eq_true band] at excluded
        contradiction

theorem publicSession_at_when {Q : List Edge → Prop} (L : LateFacts Q) (base : SessionWhen Q)
    (handlers : Pid1HandlerPremises) {h s w} (q : Q h) (frames : FramesAt h) (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x402528) : s.regValue .r15 = 0x451040 :=
  publicR15Visible_when L base handlers q frames inv _ (Control.activeContext sel.1 sel.2)
    (by change inResultBlock s.RIP.toNat; rw [pc]; decide)

end ProvableZdr.Gate.Proof.CallSetup
