import ProvableZdr.Gate.Census.Prov.OlderFrames

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup CryptoBridge FrameTable X86Proofs
open ProvableZdr.Gate.Contracts.Wire

private def region (pc : Nat) : Nat :=
  if pc ∈ [0x400000,0x400003,0x40000a] then 1
  else if 0x400980 ≤ pc ∧ pc < 0x4011a0 then 2
  else if 0x4005f0 ≤ pc ∧ pc < 0x400980 then 3
  else if 0x400400 ≤ pc ∧ pc < 0x400510 then 4
  else if 0x400560 ≤ pc ∧ pc < 0x4005e6 then 5 else 0

private def rootAllowed (cs : List CallFrame) (pc : BitVec 64) : Prop :=
  match region pc.toNat with
  | 1 => cs = []
  | 2 => ∃ f, cs = [f] ∧ f.slot = 0x44bff8
  | 3 => ∃ f, cs = [f] ∧ f.slot = 0x44dff8
  | 4 => ∃ f tail, cs = f :: tail ∧ f.edge.before.RIP.toNat ∈ gateDirectSources 0x400400
  | 5 => ∃ f tail, cs = f :: tail ∧ f.edge.before.RIP.toNat = 0x400ab7
  | _ => True

private theorem untracked (cs : List CallFrame) {pc : BitVec 64} (out : region pc.toNat = 0) :
    rootAllowed cs pc := by simp [rootAllowed,out]

private def nextTargets (pc : Nat) : NextPC → List Nat
  | .fall dest => [dest.toNat]
  | .branch dest fall => dest.toNat :: fall.toList.map BitVec.toNat
  | .rep dest => [pc,dest.toNat]
  | .switch j => (List.range j.count).map fun k => (rodataTarget (j.offset+8*k)).toNat
  | _ => []

private def callOk (pc dst : Nat) (se : StackEffect) : Bool :=
  region dst == 0 || (se == .callPush 5 &&
    ((pc == 0x40000a && dst == 0x400980) ||
     ((pc == 0x40008a && dst == 0x4005f0) ||
      ((decide (pc ∈ gateDirectSources 0x400400) && dst == 0x400400) ||
       (pc == 0x400ab7 && dst == 0x400560)))))

private def checkedRoot (pc : Nat) : StepKind → Bool
  | .sys => region (pc+2) == 0
  | .ord se np =>
    match np with
    | .callDirect target | .callIndirect target =>
      callOk pc target.toNat se
    | .ret => se == .retPop
    | _ => (nextTargets pc np).all (fun dst =>
        region dst == 0 || (region dst == region pc && gateKeepsFrames pc))

def RootRows : Prop :=
    (All.allEntries.map (fun (pc,k) => (pc.toNat,checkedRoot pc.toNat k))).all Prod.snd = true

def RootContinuations : Prop := (gateCallSites.map (fun r =>
    (r.pc.toNat,(r.pc + BitVec.ofNat 64 r.form.length).toNat))).all (fun (src,dst) =>
      region dst == 0 || region dst == region src) = true

private def pivotPath (cleanup : Bool) : InstructionPath :=
  ⟨fun j => if cleanup then (if j = 0 then 0x400083 else 0x40008a)
    else (if j = 0 then 0x400003 else 0x40000a),1⟩

private theorem pivotVisible (cleanup : Bool) {h s w ctx} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (vis : Control.scrubContext s = some ctx)
    (pc : ctx.RIP = (pivotPath cleanup).pc 1) :
    ctx.get .rsp = (if cleanup then 0x44e000 else 0x44c000) ∧ (cleanup = true → callStack h = []) := by
  have reach := inv.reached
  induction reach generalizing w ctx with
  | boot _ loaded =>
    have init := Control.bootContext (boot_machine (img := Img.image) rfl loaded).entry
      (boot_pid1_process loaded).2 ctx vis
    rw [pc] at init
    cases cleanup <;> contradiction
  | @snoc h s d u es _ step ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨v,src⟩ := inv.prefix h.length e (by simp [e])
    have prior : Invariant installed h s v := by simpa using src
    have earlier : PriorTransfers h := by
      intro pre a tail eq
      exact past (pre := pre) (post := tail ++ [e]) (by simp [eq,e])
    have arrival : (pivotPath cleanup).arrival e 0 := by
      apply Classical.byContradiction
      intro bad
      exact past.noExceptional (p := pivotPath cleanup) inv (by cases cleanup <;> unfold ProtectedInterior <;> decide +kernel)
        (by cases cleanup <;> decide +kernel) ⟨h,e,[],v,rfl,prior,⟨0,by change 0 < 1; decide⟩,⟨ctx,vis,pc⟩,bad⟩
    rcases arrival with ⟨quiet,before,found,ip⟩ | ⟨ran,_⟩
    · have kept := idle_keeps_scrub Receive.pid1VisibleKept_closed prior (machines e (by simp [e]))
        step quiet found
      obtain rfl := Option.some.inj (kept.symm.trans vis)
      obtain ⟨sp,retired⟩ := ih prior earlier (fun a mem => machines a (List.mem_append_left _ mem)) found ip
      exact ⟨sp,fun flag => by rw [callStack_snoc,Coverage.stackChange_of_peer quiet]; exact retired flag⟩
    · obtain ⟨⟨i,dec⟩,sel,ip⟩ := Receive.parent_run ran
      change d = .run i at dec
      subst d
      cases cleanup with
      | false =>
        have row := F400000.step400003 prior sel ip step
        have active : Control.selected u := ⟨row.1.current.trans sel.1,by rw [row.1.task]; exact sel.2⟩
        obtain rfl := Option.some.inj ((Control.activeContext active.1 active.2).symm.trans vis)
        exact ⟨row.2.1.1,by intro bad; contradiction⟩
      | true =>
        have row := F400083.step400083 prior sel ip step
        have active : Control.selected u := ⟨row.1.current.trans sel.1,by rw [row.1.task]; exact sel.2⟩
        obtain rfl := Option.some.inj ((Control.activeContext active.1 active.2).symm.trans vis)
        exact ⟨row.2.1.1,fun _ => by rw [callStack_snoc,row.2.1.2]; rfl⟩

private theorem rootReturned {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (continuations : RootContinuations) (aligned : StackAndSwitch h s) (live : LiveFrames h s) (ret : NextPC.ret.Holds s u)
    (pop : stackChange ⟨s,.run i,u,es⟩ = .pop)
    (past : ∀ pre e post, h = pre ++ e :: post →
      Control.selected e.before → rootAllowed (callStack pre) e.before.RIP) :
    rootAllowed (callStack (h ++ [⟨s,.run i,u,es⟩])) u.RIP := by
  obtain ⟨f,tail,head,sp⟩ := (privconst% ProvableZdr.Gate.Census.StackAligned
    ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) aligned inv on ret.1.1 ret.1.2.1 ret.1.2.2
  have mem : f ∈ callStack h := head ▸ List.mem_cons_self
  have dest : u.RIP = f.continuation := ret.2.trans ((live f mem).stackTop_eq on sp)
  obtain ⟨pre,post,split,_,base,_⟩ := callStack_interval (above := []) head
  obtain ⟨_,_,_,sel,_,size⟩ := callStack_origin mem
  obtain ⟨row,listed,ip,len⟩ := gateCallSite_of_length size
  have ck := List.all_eq_true.mp continuations _ (List.mem_map.mpr ⟨row,listed,rfl⟩)
  have retPC : f.continuation = row.pc + BitVec.ofNat 64 row.form.length := by
    rw [← ip,len]; rfl
  change (region (row.pc + BitVec.ofNat 64 row.form.length).toNat == 0 ||
    region (row.pc + BitVec.ofNat 64 row.form.length).toNat == region row.pc.toNat) = true at ck
  rw [← retPC,← dest,← ip] at ck
  rw [callStack_snoc,pop,adjustStack,head,List.tail_cons,← base]
  simp only [Bool.or_eq_true,beq_iff_eq] at ck
  rcases ck with outside | same
  · exact untracked _ outside
  · simpa only [rootAllowed,same] using past _ _ _ split sel

private theorem rootNext {h : List Edge} {s u : KernelState} {i es np}
    (old : rootAllowed (callStack h) s.RIP)
    (ok : (nextTargets s.RIP.toNat np).all (fun dst =>
      region dst == 0 || (region dst == region s.RIP.toNat && gateKeepsFrames s.RIP.toNat)) = true)
    (mem : u.RIP.toNat ∈ nextTargets s.RIP.toNat np) :
    rootAllowed (callStack (h ++ [⟨s,.run i,u,es⟩])) u.RIP := by
  have rule := List.all_eq_true.mp ok _ mem
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at rule
  rcases rule with out | ⟨same,keep⟩
  · exact untracked _ out
  · rw [callStack_snoc,stackChange_of_keepPC (e := ⟨s,.run i,u,es⟩) keep,adjustStack]
    unfold rootAllowed at old ⊢
    simpa only [same] using old

private theorem rootCall {h s w i u es se target} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before)
    (on : Control.selected s) (old : rootAllowed (callStack h) s.RIP)
    (push : StackEffect.Holds se s u i es) (atTarget : u.RIP = target)
    (rule : callOk s.RIP.toNat target.toNat se = true) :
    rootAllowed (callStack (h ++ [⟨s,.run i,u,es⟩])) u.RIP := by
  simp only [callOk,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at rule
  rcases rule with out | ⟨rfl,⟨src,dst⟩ | ⟨src,dst⟩ | ⟨src,dst⟩ | ⟨src,dst⟩⟩
  · exact untracked _ (atTarget ▸ out)
  · have ip : s.RIP = 0x40000a := BitVec.toNat_inj.mp src
    have boot : callStack h = [] := by simpa [rootAllowed,ip,region] using old
    have reg : region u.RIP.toNat = 2 := by rw [atTarget,dst]; decide
    have sp : stackPtr s = 0x44c000 := (pivotVisible false inv past machines (Control.activeContext on.1 on.2) ip).1
    simp only [rootAllowed,reg,callStack_snoc,push.2,adjustStack,boot]
    exact ⟨_,rfl,by change stackPtr s - 8 = _; rw [sp]; rfl⟩
  · have ip : s.RIP = 0x40008a := BitVec.toNat_inj.mp src
    obtain ⟨sp,retired⟩ := pivotVisible true inv past machines (Control.activeContext on.1 on.2) ip
    have reg : region u.RIP.toNat = 3 := by rw [atTarget,dst]; decide
    change stackPtr s = 0x44e000 at sp
    simp only [rootAllowed,reg,callStack_snoc,push.2,adjustStack,retired rfl]
    exact ⟨_,rfl,by change stackPtr s - 8 = _; rw [sp]; rfl⟩
  · have reg : region u.RIP.toNat = 4 := by rw [atTarget,dst]; decide
    simp only [rootAllowed,reg,callStack_snoc,push.2,adjustStack]
    exact ⟨_,_,rfl,src⟩
  · have reg : region u.RIP.toNat = 5 := by rw [atTarget,dst]; decide
    simp only [rootAllowed,reg,callStack_snoc,push.2,adjustStack]
    exact ⟨_,_,rfl,src⟩

private theorem rootSys {h : List Edge} {s u : KernelState} {i es task ent}
    (found : u.external.task? pid1 = some task) (phase : task.phase = .syscall ent)
    (issue : Pid1Phase.Issued s ent) : SiteControl rootAllowed (h ++ [⟨s,.run i,u,es⟩]) u := by
  rintro ctx (⟨sel,rfl⟩ | ⟨t,lookup,parked⟩ | ⟨t,en,v,lookup,carries,rfl⟩)
  · exact (by simp [Control.selected,found,phase,Task.Phase.isUser] at sel : False).elim
  · cases Option.some.inj (found.symm.trans lookup); rw [phase] at parked; cases parked
  · cases Option.some.inj (found.symm.trans lookup)
    rw [phase] at carries
    have same : en = ent := by rcases carries with p | ⟨_,p⟩ | ⟨_,p⟩ <;> cases p; rfl
    subst en
    apply untracked
    change region ent.returnPoint.rip.toNat = 0
    rw [issue.ret]
    have saved : ∀ pc ∈ syscallPCs.map BitVec.toNat, region ((pc+2) % 2^64) = 0 := by decide +kernel
    exact saved _ (List.mem_map.mpr ⟨_,issue.site,rfl⟩)

private theorem rootGateStep {h s w i u es} (rows : RootRows) (continuations : RootContinuations)
    (inv : Invariant installed h s w) (on : Control.selected s) (gate : Control.GateInstruction s)
    (past : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before) (aligned : StackAndSwitch h s) (live : LiveFrames h s)
    (old : rootAllowed (callStack h) s.RIP)
    (ancestors : ∀ pre e post, h = pre ++ e :: post →
      Control.selected e.before → rootAllowed (callStack pre) e.before.RIP)
    (step : Engine.step P s (.run i) = .next u es) : SiteControl rootAllowed (h ++ [⟨s,.run i,u,es⟩]) u := by
  obtain ⟨k,listed,spec⟩ := All.stepSpec_of_reached (gate_reached_of_gateInstruction gate)
  have ok : checkedRoot s.RIP.toNat k = true :=
    List.all_eq_true.mp rows _ (List.mem_map.mpr ⟨_,listed,rfl⟩)
  have actual := spec inv on rfl step
  cases k with
  | sys =>
    obtain ⟨t,en,found,ph,issue,_,_⟩ := actual
    exact rootSys found ph issue
  | ord se np =>
    obtain ⟨row,sp,flow⟩ := actual
    have selected : Control.selected u := ⟨row.current.trans on.1,by rw [row.task]; exact on.2⟩
    refine site_control_selected (allowed := rootAllowed) (h := h ++ [⟨s,.run i,u,es⟩]) selected ?_
    cases np with
    | fall dest => exact rootNext old ok (by simp [nextTargets,flow.1])
    | branch dest fall =>
      apply rootNext old ok
      rcases flow.2.2.2.2 with dst | ⟨v,choice,dst,_⟩
      · simp [nextTargets,dst]
      · simp [nextTargets,choice,dst]
    | rep dest =>
      apply rootNext old ok
      rcases flow.2.2.2 with same | dst <;> simp [nextTargets, *]
    | switch j =>
      have bound := aligned.switch.bound on j flow.1
      exact rootNext old ok (List.mem_map.mpr ⟨_,List.mem_range.mpr bound,
        congrArg BitVec.toNat (flow.2 bound).1.symm⟩)
    | callDirect dest | callIndirect dest => exact rootCall inv past machines on old sp flow.1 ok
    | ret =>
      have action : se = .retPop := beq_iff_eq.mp ok
      subst se
      exact rootReturned inv on continuations aligned live flow sp.2 ancestors

private theorem outsideRegion {a : Nat} (outside : a < 0x400000 ∨ 0x4011a0 ≤ a) : region a = 0 := by
  unfold region
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  (repeat' split) <;> omega

private theorem rootCrypto {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (live : Control.LiveCrypto h s) (step : Engine.step P s (.run i) = .next u es) :
    SiteControl rootAllowed (h ++ [⟨s,.run i,u,es⟩]) u := by
  obtain ⟨_,_,selected,inner | returned⟩ := LiveCryptoDF.liveCrypto_step_stack inv live on step
  · refine site_control_selected (allowed := rootAllowed) (h := h ++ [⟨s,.run i,u,es⟩]) selected ?_
    exact untracked _ (outsideRegion (by have := inner.2.1; omega))
  · obtain ⟨_,_,_,_,ret,_,_,_,_,_,ip,_,_,lo,high,_⟩ := returned
    refine site_control_selected (allowed := rootAllowed) (h := h ++ [⟨s,.run i,u,es⟩]) selected ?_
    apply untracked
    rw [ip,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact outsideRegion (.inr lo)

private def RootArchive (h : List Edge) : Prop := ∀ pre e post, h = pre ++ e :: post →
  MachineInv e.before ∧ LiveFrames pre e.before ∧ StackAndSwitch pre e.before

set_option maxRecDepth 4096 in
private theorem rootHistory (rows : RootRows) (cont : RootContinuations) {h s w}
    (inv : Invariant installed h s w) (past : PriorTransfers h) (archive : RootArchive h) :
    SiteControl rootAllowed h s := by
  suffices go : ∀ n {h s w}, h.length = n → Invariant installed h s w → PriorTransfers h →
      RootArchive h → SiteControl rootAllowed h s from go _ rfl inv past archive
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h terminal w len inv past archive
    cases inv.reached with
    | boot ok loaded =>
      have ip := (boot_machine (img := Img.image) rfl loaded).entry
      obtain ⟨t,found,user⟩ := (boot_pid1_process loaded).2
      rintro ctx (⟨_,rfl⟩ | ⟨t',lookup,parked⟩ | ⟨t',en,v,lookup,carries,rfl⟩)
      · change rootAllowed [] terminal.RIP
        simp [rootAllowed,region,ip]
      · cases Option.some.inj (found.symm.trans lookup); rw [user] at parked; cases parked
      · cases Option.some.inj (found.symm.trans lookup)
        rcases carries with ph | ⟨_,ph⟩ | ⟨_,ph⟩ <;> rw [user] at ph <;> cases ph
    | @snoc h s d _ es _ step =>
      let e : Edge := ⟨s,d,terminal,es⟩
      have total : (h ++ [e]).length = n := len
      have smaller : h.length < n := by simp at total; omega
      have restrict {a b : List Edge} (eq : h ++ [e] = a ++ b) : PriorTransfers a ∧ RootArchive a := by
        constructor
        · intro pre x tail cut
          exact past (pre := pre) (post := tail ++ b) (by change h ++ [e] = _; simp [eq,cut])
        · intro pre x tail cut
          exact archive pre x (tail ++ b) (by change h ++ [e] = _; simp [eq,cut])
      obtain ⟨v,src⟩ := inv.prefix h.length e (by simp [e])
      have prior : Invariant installed h s v := by simpa using src
      obtain ⟨earlier,earlierArchive⟩ := restrict (a := h) (b := [e]) rfl
      obtain ⟨mi,live,aligned⟩ := archive h e [] rfl
      have old := ih h.length smaller rfl prior earlier earlierArchive
      apply site_control_next (allowed := rootAllowed) prior mi old step
      intro i dec on
      subst d
      rcases prior.endpoint.refined.machine.control on with gate | crypto
      · apply rootGateStep rows cont prior on gate earlier _ aligned live (old _ (.inl ⟨on,rfl⟩)) _ step
        · intro x mem
          obtain ⟨a,b,split⟩ := List.append_of_mem mem
          exact (earlierArchive a x b split).1
        · intro pre x tail eq sel
          obtain ⟨v',prev⟩ := prior.prefix pre.length x (by simp [eq])
          have before : Invariant installed pre x.before v' := by simpa [eq] using prev
          have cut : h ++ [e] = pre ++ (x :: tail ++ [e]) := by simp [eq]
          obtain ⟨xs,xa⟩ := restrict cut
          have shorter : pre.length < h.length := by simp [eq]
          exact (ih pre.length (by omega) rfl before xs xa) _ (.inl ⟨sel,rfl⟩)
      · exact rootCrypto prior on crypto step

/-- At any visible instruction of gate_main the sole live return frame is
the original CALL on the boot control stack. -/
theorem gateMainRoot_of_rows (rows : RootRows) (cont : RootContinuations) {h s w}
    (inv : Invariant installed h s w) (past : PriorTransfers h)
    (archive : ∀ pre e post, h = pre ++ e :: post →
      MachineInv e.before ∧ LiveFrames pre e.before ∧ StackAndSwitch pre e.before)
    (on : Control.selected s) (lo : 0x400980 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x4011a0) :
    ∃ f, callStack h = [f] ∧ f.slot = 0x44bff8 := by
  have cut := rootHistory rows cont inv past archive _ (.inl ⟨on,rfl⟩)
  have reg : region s.RIP.toNat = 2 := by
    unfold region
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    split <;> first | omega | simp [lo,hi]
  change rootAllowed (callStack h) s.RIP at cut
  simpa only [rootAllowed,reg] using cut

/-- All earlier frames have been retired when PID 1 runs gate_cleanup. -/
theorem cleanupRoot_of_rows (rows : RootRows) (cont : RootContinuations) {h s w}
    (inv : Invariant installed h s w) (past : PriorTransfers h)
    (archive : ∀ pre e post, h = pre ++ e :: post →
      MachineInv e.before ∧ LiveFrames pre e.before ∧ StackAndSwitch pre e.before)
    (on : Control.selected s) (lo : 0x4005f0 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x400980) :
    ∃ f, callStack h = [f] ∧ f.slot = 0x44dff8 := by
  have cut := rootHistory rows cont inv past archive _ (.inl ⟨on,rfl⟩)
  have reg : region s.RIP.toNat = 3 := by
    unfold region
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    split <;> first | omega | (split <;> first | omega | simp [lo,hi])
  change rootAllowed (callStack h) s.RIP at cut
  simpa only [rootAllowed,reg] using cut

/-- In Request.cleanup the current frame is one of the measured calls from gate_phase. -/
theorem requestCleanupCaller_of_rows (rows : RootRows) (cont : RootContinuations) {h s w}
    (inv : Invariant installed h s w) (past : PriorTransfers h)
    (archive : ∀ pre e post, h = pre ++ e :: post →
      MachineInv e.before ∧ LiveFrames pre e.before ∧ StackAndSwitch pre e.before)
    (on : Control.selected s) (lo : 0x400400 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x400510) :
    ∃ f tail, callStack h = f :: tail ∧ f.edge.before.RIP.toNat ∈ gateDirectSources 0x400400 := by
  have cut := rootHistory rows cont inv past archive _ (.inl ⟨on,rfl⟩)
  have reg : region s.RIP.toNat = 4 := by
    unfold region
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    split <;> first | omega | (split <;> first | omega | (split <;> first | omega | simp [lo,hi]))
  change rootAllowed (callStack h) s.RIP at cut
  simpa only [rootAllowed,reg] using cut

/-- The frame of the heartbeat helper originates at its one call in gate_main. -/
theorem heartbeatCaller_of_rows (rows : RootRows) (cont : RootContinuations) {h s w}
    (inv : Invariant installed h s w) (past : PriorTransfers h)
    (archive : ∀ pre e post, h = pre ++ e :: post →
      MachineInv e.before ∧ LiveFrames pre e.before ∧ StackAndSwitch pre e.before)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x4005ab) :
    ∃ f tail, callStack h = f :: tail ∧ f.edge.before.RIP.toNat = 0x400ab7 := by
  have cut := rootHistory rows cont inv past archive _ (.inl ⟨on,rfl⟩)
  have reg : region s.RIP.toNat = 5 := by rw [pc]; decide
  change rootAllowed (callStack h) s.RIP at cut
  simpa only [rootAllowed,reg] using cut

end ProvableZdr.Gate.Proof.Census.Prov
