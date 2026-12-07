import ProvableZdr.Gate.Proof.ReadyPreludeRows
import ProvableZdr.Gate.Census.IdleScrub

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess CallSetup

private def readyFrames (j : Nat) : List Nat :=
  if j ≤ 4 then [] else if j ≤ 8 then [0x400e4a] else [0x400025,0x400e4a]

private theorem ready_frames_step (j : Fin 36) {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = readyPrepPC j)
    (known : readyFrames j <+: (callStack h).map (fun f => f.continuation.toNat))
    (step : Engine.step P s (.run i) = .next u es) :
    readyFrames (j.val+1) <+: (callStack (h ++ [⟨s,.run i,u,es⟩])).map (fun f => f.continuation.toNat) := by
  have push {dest : BitVec 64} (n : Nat) (direct : gateCallLength s.RIP.toNat = some 5)
      (target : relativeBranchAt s.RIP.toNat = some dest) (ret : (BitVec.add s.RIP 5).toNat = n)
      (new : readyFrames (j.val+1) = n :: readyFrames j) :
      readyFrames (j.val+1) <+: (callStack (h ++ [⟨s,.run i,u,es⟩])).map (fun f => f.continuation.toNat) := by
    obtain ⟨_,_,_,_,_,_,stack⟩ := Receive.direct_call_exec inv.endpoint.refined.machine sel direct target step
    rw [new,stack,List.map_cons]
    exact List.cons_prefix_cons.mpr ⟨ret.symm,known⟩
  by_cases outer : j.val = 4
  · have p : s.RIP = 0x400e45 := pc.trans (by change readyPrepPC j.val = _; rw [outer]; rfl)
    apply push (dest := 0x400014) 0x400e4a <;> first | (rw [p]; decide +kernel) | (rw [outer]; rfl)
  by_cases inner : j.val = 8
  · have p : s.RIP = 0x400020 := pc.trans (by change readyPrepPC j.val = _; rw [inner]; rfl)
    apply push (dest := 0x4011a0) 0x400025 <;> first | (rw [p]; decide +kernel) | (rw [inner]; rfl)
  have check : ∀ j ∈ List.range 36, j ≠ 4 → j ≠ 8 →
      readyFrames (j+1) = readyFrames j ∧ gateKeepsFrames (readyPrepPC j).toNat = true := by decide +kernel
  obtain ⟨same,kept⟩ := check _ (List.mem_range.mpr j.isLt) outer inner
  rw [same,callStack_snoc,stackChange_of_keepPC (e := ⟨s,.run i,u,es⟩) (pc ▸ kept)]
  exact known

private theorem tag_from_context {s u : KernelState} {j : Nat}
    (ctx : Machine.ThreadContext.capture u = Machine.ThreadContext.capture s)
    (tag : ReadyTag j s) : ReadyTag j u := by
  have dx : u.regValue .rdx = s.regValue .rdx := congrArg (fun c : Machine.ThreadContext => c.get .rdx) ctx
  have ax : u.regValue .rax = s.regValue .rax := congrArg (fun c : Machine.ThreadContext => c.get .rax) ctx
  have fl : u.RFLAGS = s.RFLAGS := congrArg Machine.ThreadContext.RFLAGS ctx
  unfold ReadyTag at *
  split at tag <;> simp_all

private theorem idle_frames {h : List Edge} {e : Edge} (idle : parentInstruction e = none) :
    callStack (h ++ [e]) = callStack h := by
  have keep : stackChange e = .keep := by
    cases e with
    | mk s d u es =>
      cases d <;> try rfl
      have other : ¬ Control.selected s := fun sel => by
        simp [parentInstruction,sel.1,sel.2] at idle
      simp [stackChange,other]
  rw [callStack_snoc,keep]
  rfl

/-- From gate_main's READY marker, reaching any syscall requires PID 1 to
execute the seal CALL with both dispatcher frames still on its own stack.
Scheduling may park the parent before either frame has been pushed. -/
theorem ready_aes_before_issue (machine : Receive.ReachedMachineInv) (kept : Receive.Pid1VisibleKept)
    {pre start body last w} (inv : Invariant installed (pre ++ body) last w)
    (path : DispatcherPath start body last) (chosen : Control.selected start) (mark : start.RIP = 0x400e30)
    (endSel : Control.selected last) (issue : last.RIP ∈ syscallPCs) :
    ∃ mid s i u es tail, body = mid ++ (⟨s,.run i,u,es⟩ : Edge) :: tail ∧ Control.selected s ∧
      s.RIP = 0x401319 ∧ [0x400025,0x400e4a] <+: (callStack (pre ++ mid)).map (fun f => f.continuation.toNat) := by
  suffices walk : ∀ (j : Fin 37) (cpu : KernelState),
      Control.scrubContext start = some (Machine.ThreadContext.capture cpu) → cpu.RIP = readyPrepPC j →
      ReadyTag j cpu → readyFrames j <+: (callStack pre).map (fun f => f.continuation.toNat) →
      ∃ mid s i u es tail, body = mid ++ (⟨s,.run i,u,es⟩ : Edge) :: tail ∧ Control.selected s ∧
        s.RIP = 0x401319 ∧ [0x400025,0x400e4a] <+: (callStack (pre ++ mid)).map (fun f => f.continuation.toNat) by
    exact walk 0 start (Control.activeContext chosen.1 chosen.2) mark trivial (List.nil_prefix)
  clear chosen mark
  induction path generalizing pre with
  | @nil last =>
    intro j cpu visible ip _ _
    have eq := Option.some.inj ((Control.activeContext endSel.1 endSel.2).symm.trans visible)
    have none : ∀ j ∈ List.range 37, (readyPrepPC j).toNat ∉ syscallPCs.map BitVec.toNat := by decide +kernel
    have pc : last.RIP = readyPrepPC j := (congrArg Machine.ThreadContext.RIP eq).trans ip
    exact (none _ (List.mem_range.mpr j.isLt) (List.mem_map.mpr ⟨_,issue,congrArg BitVec.toNat pc⟩)).elim
  | @cons a d u es tail last step permit path ih =>
    intro j cpu visible ip tag frames
    let e := Edge.mk a d u es
    obtain ⟨v,arch⟩ := inv.prefix pre.length e (by simp [e])
    have src : Invariant installed pre a v := by simpa [e] using arch
    have later : Invariant installed ((pre ++ [e]) ++ tail) last w := by simpa [e] using inv
    have advance (k : Fin 37) (z : KernelState) (seen : Control.scrubContext u = some (Machine.ThreadContext.capture z))
        (pc : z.RIP = readyPrepPC k) (t : ReadyTag k z)
        (stk : readyFrames k <+: (callStack (pre ++ [e])).map (fun f => f.continuation.toNat)) :
        ∃ mid s i u' events rest, e :: tail = mid ++ (⟨s,.run i,u',events⟩ : Edge) :: rest ∧ Control.selected s ∧
          s.RIP = 0x401319 ∧ [0x400025,0x400e4a] <+: (callStack (pre ++ mid)).map (fun f => f.continuation.toNat) := by
      obtain ⟨mid,s,i,u',events,rest,eq,sel,addr,known⟩ := ih later endSel issue k z seen pc t stk
      exact ⟨e::mid,s,i,u',events,rest,congrArg (e :: ·) eq,sel,addr,by simpa using known⟩
    cases id : parentInstruction e with
    | none =>
      apply advance j cpu (Census.idle_keeps_scrub kept src (machine src) step id visible) ip tag
      rwa [idle_frames id]
    | some pc =>
      obtain ⟨i,run,sel,_⟩ := parentInstruction_source id
      change d = .run i at run
      subst d
      have eq := Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans visible)
      have atPC : a.RIP = readyPrepPC j := (congrArg Machine.ThreadContext.RIP eq).trans ip
      by_cases more : j.val < 36
      · let k : Fin 36 := ⟨j,more⟩
        obtain ⟨next,dest,t⟩ := ready_prep_step k src sel atPC (tag_from_context eq tag) step
        exact advance ⟨j.val+1,by omega⟩ u (Control.activeContext next.1 next.2) dest t (ready_frames_step k src sel atPC frames step)
      · have done_ : j.val = 36 := by have := j.isLt; omega
        exact ⟨[],a,i,u,es,tail,rfl,sel,atPC.trans (by rw [done_]; rfl),by simpa [done_,readyFrames] using frames⟩

end ProvableZdr.Gate.Proof
