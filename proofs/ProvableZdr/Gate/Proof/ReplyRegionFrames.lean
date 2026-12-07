import ProvableZdr.Gate.Proof.ReplyPanic
import ProvableZdr.Gate.Contracts.Coverage.LiveFramesOwn
import ProvableZdr.Gate.Contracts.CallSetup.LastArrival

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser CallSetup Census

private abbrev replyFrames (h : List Edge) :=
  [0x400025,0x400ecf] <+: (callStack h).map (fun f => f.continuation.toNat)

private theorem peer_before_region (machine : Receive.ReachedMachineInv) (kept : Receive.Pid1VisibleKept)
    {h w e p} (src : Invariant installed h e.before w)
    (step : Engine.step P e.before e.decision = .next e.after e.events) (quiet : parentInstruction e = none)
    (inRegion : inReplyRegion p = true) (after : parentAt e.after p) : parentAt e.before p := by
  obtain ⟨ctx,found,rip⟩ := after
  cases old : Control.scrubContext e.before with
  | some earlier =>
    have same := idle_keeps_scrub kept src (machine src) step quiet old
    cases Option.some.inj (same.symm.trans found)
    exact ⟨_,old,rip⟩
  | none =>
    obtain ⟨pc,mem,back⟩ := hiddenContextInstall src (machine src) step old found
    have list : syscallPCs.all (fun q => !inReplyRegion (q+2)) = true := by decide +kernel
    have outside := List.all_eq_true.mp list _ mem
    rw [←rip,back] at inRegion
    change inReplyRegion (pc+2) = true at inRegion
    have no : inReplyRegion (pc+2) = false := by simpa using outside
    cases inRegion.symm.trans no

private theorem idle_stack {e : Edge} (quiet : parentInstruction e = none) : stackChange e = .keep := by
  cases e with
  | mk s d u es =>
    cases d <;> try rfl
    have off : ¬ Control.selected s := fun on => by simp [parentInstruction,on.1,on.2] at quiet
    simp [stackChange,off]

private theorem return_call_site {h} {f : CallFrame} (mem : f ∈ callStack h)
    (zone : inReplyRegion f.continuation = true) :
    inReplyRegion f.edge.before.RIP = true ∨ f.edge.before.RIP = 0x40572f := by
  have check : gateCallSites.all (fun r => !inReplyRegion (r.pc + BitVec.ofNat 64 r.form.length) ||
      (inReplyRegion r.pc || r.pc == 0x40572f)) = true := by decide +kernel
  obtain ⟨_,_,_,_,_,length⟩ := callStack_origin mem
  obtain ⟨row,listed,pc,size⟩ := gateCallSite_of_length length
  have rule := List.all_eq_true.mp check row listed
  rw [CallFrame.continuation,pc,←size] at zone
  change inReplyRegion (row.pc + BitVec.ofNat 64 row.form.length) = true at zone
  rw [pc]
  simpa [zone,Bool.or_eq_true] using rule

/-- Inside the REP body both outer frames belong to the opcode-0x82 entry.
Each actual RET is traced to the CALL that supplied its slot. The only other
syntactic continuation is the nonreturning bounds panic. -/
theorem reply_region_frames (bounds : SwitchBounds) (machine : Receive.ReachedMachineInv)
    (kept : Receive.Pid1VisibleKept) (live : Coverage.Pid1LiveFramesOwn) (aligned : Receive.Pid1RetAlignedOwn)
    (guard : ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP = 0x4012b3 →
      Engine.step P s (.run i) = .next u es → parentAt u 0x402bdf →
      [0x400025,0x400ecf] <+: (callStack h).map (fun f => f.continuation.toNat))
    {h s w p} (inv : Invariant installed h s w) (atP : parentAt s p) (zone : inReplyRegion p = true) :
    [0x400025,0x400ecf] <+: (callStack h).map (fun f => f.continuation.toNat) := by
  have go : ∀ n {hist state cursor p}, hist.length = n → Invariant installed hist state cursor →
      parentAt state p → inReplyRegion p = true → replyFrames hist := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hist state cursor p len current atPC inside
      rcases List.eq_nil_or_concat hist with rfl | ⟨past,e,rfl⟩
      · have away : p ≠ 0x400000 := fun eq => by subst p; contradiction
        obtain ⟨pre,edge,tail,_,no,_⟩ := last_arrival current away atPC
        simp at no
      · simp only [List.concat_eq_append] at current len ⊢
        change Invariant installed (past ++ [e]) state cursor at current
        change (past ++ [e]).length = n at len
        obtain ⟨step,path⟩ := last_segment (e := e) (post := []) current.reached
        cases path
        obtain ⟨v,archive⟩ := current.prefix past.length e (by simp)
        have src : Invariant installed past e.before v := by simpa using archive
        have fewer : past.length < n := by simp at len; omega
        cases rec : parentInstruction e with
        | none =>
          obtain ⟨tail,eq⟩ := ih _ fewer rfl src (peer_before_region machine kept src step rec inside atPC) inside
          exact ⟨tail,by rw [callStack_snoc,idle_stack rec]; exact eq⟩
        | some pc =>
          obtain ⟨i,chosen,on,_⟩ := parentInstruction_source rec
          cases e with
          | mk a d b es =>
            change d = .run i at chosen
            subst d
            rcases reply_region_arrival bounds src on step atPC inside with ⟨stay,body | ⟨entry,hit⟩⟩ | ⟨ret,pop⟩
            · have earlier := ih _ fewer rfl src ⟨_,Control.activeContext on.1 on.2,rfl⟩ body
              simpa [replyFrames,callStack_snoc,stay,adjustStack] using earlier
            · have earlier := guard src on entry step (hit ▸ atPC)
              simpa [replyFrames,callStack_snoc,stay,adjustStack] using earlier
            · obtain ⟨f,older,top,slot⟩ := aligned src on ret.1 ret.2.1 ret.2.2
              have mem : f ∈ callStack past := top ▸ List.mem_cons_self
              obtain ⟨pre,mid,c,j,cut,before,held,callSrc,ran,callOn,_,_,word,_⟩ :=
                ret_origin_of_slot src on ret.1 ret.2.1 ret.2.2 step atPC top (live src f mem) slot
              have cont : f.continuation = p := (live_frame_pushed_word src mem).2.2.1.symm.trans word
              rcases return_call_site mem (cont ▸ inside) with caller | panic
              · have shorter : pre.length < n := by rw [cut] at fewer; simp at fewer; omega
                have earlier := ih _ shorter rfl callSrc ⟨_,Control.activeContext callOn.1 callOn.2,rfl⟩ caller
                simpa [replyFrames,callStack_snoc,pop,adjustStack,top,before] using earlier
              · have reaching : Invariant installed (pre ++ f.edge :: mid) a v := cut ▸ src
                obtain ⟨called,bodyPath⟩ := last_segment (e := f.edge) reaching.reached
                obtain ⟨_,_,first,atEntry,_⟩ := Receive.direct_call_exec (dest := 0x405e40)
                  callSrc.endpoint.refined.machine callOn (by rw [panic]; decide +kernel)
                  (by rw [panic]; decide +kernel) (ran ▸ called)
                exact (reply_panic_cannot_return machine kept (h := pre ++ [f.edge])
                  (by simpa using reaching) bodyPath held first atEntry on ret).elim
  exact go _ rfl inv atP zone

/-! ## The same frames from per-state facts carried down the history -/

private theorem peer_before_region_on (kept : Receive.Pid1VisibleKept)
    {h w e p} (src : Invariant installed h e.before w) (mi : MachineInv e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events) (quiet : parentInstruction e = none)
    (inRegion : inReplyRegion p = true) (after : parentAt e.after p) : parentAt e.before p := by
  obtain ⟨ctx,found,rip⟩ := after
  cases old : Control.scrubContext e.before with
  | some earlier =>
    have same := idle_keeps_scrub kept src mi step quiet old
    cases Option.some.inj (same.symm.trans found)
    exact ⟨_,old,rip⟩
  | none =>
    obtain ⟨pc,mem,back⟩ := hiddenContextInstall src mi step old found
    have list : syscallPCs.all (fun q => !inReplyRegion (q+2)) = true := by decide +kernel
    have outside := List.all_eq_true.mp list _ mem
    rw [←rip,back] at inRegion
    change inReplyRegion (pc+2) = true at inRegion
    have no : inReplyRegion (pc+2) = false := by simpa using outside
    cases inRegion.symm.trans no

/-- `reply_region_frames` with each premise read at one state from a fact `Q` that holds at the
current state and passes to the source of every earlier edge. -/
theorem reply_region_frames_when (Q : List Edge → KernelState → Prop)
    (down : ∀ {h s pre e tail}, Q h s → h = pre ++ e :: tail → Q pre e.before)
    (mi : ∀ {h s}, Q h s → MachineInv s)
    (machines : ∀ {h s}, Q h s → ∀ x ∈ h, MachineInv x.before)
    (bound : ∀ {h s}, Q h s → Census.SwitchAt h s)
    (kept : Receive.Pid1VisibleKept)
    (live : ∀ {h s w}, Q h s → Invariant installed h s w → LiveFrames h s)
    (aligned : ∀ {h s}, Q h s → Receive.Pid1RetAlignedAt h s)
    (guard : ∀ {h s w i u es}, Q h s → Invariant installed h s w → Control.selected s →
      s.RIP = 0x4012b3 → Engine.step P s (.run i) = .next u es → parentAt u 0x402bdf →
      [0x400025,0x400ecf] <+: (callStack h).map (fun f => f.continuation.toNat))
    {h s w p} (inv : Invariant installed h s w) (q : Q h s) (atP : parentAt s p)
    (zone : inReplyRegion p = true) :
    [0x400025,0x400ecf] <+: (callStack h).map (fun f => f.continuation.toNat) := by
  have go : ∀ n {hist state cursor p}, hist.length = n → Invariant installed hist state cursor →
      Q hist state → parentAt state p → inReplyRegion p = true → replyFrames hist := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hist state cursor p len current qNow atPC inside
      rcases List.eq_nil_or_concat hist with rfl | ⟨past,e,rfl⟩
      · have away : p ≠ 0x400000 := fun eq => by subst p; contradiction
        obtain ⟨pre,edge,tail,_,no,_⟩ := last_arrival current away atPC
        simp at no
      · simp only [List.concat_eq_append] at current len qNow ⊢
        change Invariant installed (past ++ [e]) state cursor at current
        change (past ++ [e]).length = n at len
        have qPast : Q past e.before := down qNow (tail := []) rfl
        obtain ⟨step,path⟩ := last_segment (e := e) (post := []) current.reached
        cases path
        obtain ⟨v,archive⟩ := current.prefix past.length e (by simp)
        have src : Invariant installed past e.before v := by simpa using archive
        have fewer : past.length < n := by simp at len; omega
        cases rec : parentInstruction e with
        | none =>
          obtain ⟨tail,eq⟩ := ih _ fewer rfl src qPast
            (peer_before_region_on kept src (mi qPast) step rec inside atPC) inside
          exact ⟨tail,by rw [callStack_snoc,idle_stack rec]; exact eq⟩
        | some pc =>
          obtain ⟨i,chosen,on,_⟩ := parentInstruction_source rec
          cases e with
          | mk a d b es =>
            change d = .run i at chosen
            subst d
            rcases reply_region_arrival_at (bound qPast) src on step atPC inside with
              ⟨stay,body | ⟨entry,hit⟩⟩ | ⟨ret,pop⟩
            · have earlier := ih _ fewer rfl src qPast ⟨_,Control.activeContext on.1 on.2,rfl⟩ body
              simpa [replyFrames,callStack_snoc,stay,adjustStack] using earlier
            · have earlier := guard qPast src on entry step (hit ▸ atPC)
              simpa [replyFrames,callStack_snoc,stay,adjustStack] using earlier
            · obtain ⟨f,older,top,slot⟩ := aligned qPast src on ret.1 ret.2.1 ret.2.2
              have mem : f ∈ callStack past := top ▸ List.mem_cons_self
              obtain ⟨pre,mid,c,j,cut,before,held,callSrc,ran,callOn,_,_,word,_⟩ :=
                ret_origin_of_slot src on ret.1 ret.2.1 ret.2.2 step atPC top (live qPast src f mem) slot
              have cont : f.continuation = p := (live_frame_pushed_word src mem).2.2.1.symm.trans word
              rcases return_call_site mem (cont ▸ inside) with caller | panic
              · have shorter : pre.length < n := by rw [cut] at fewer; simp at fewer; omega
                have earlier := ih _ shorter rfl callSrc (down qPast cut)
                  ⟨_,Control.activeContext callOn.1 callOn.2,rfl⟩ caller
                simpa [replyFrames,callStack_snoc,pop,adjustStack,top,before] using earlier
              · have reaching : Invariant installed (pre ++ f.edge :: mid) a v := cut ▸ src
                obtain ⟨called,bodyPath⟩ := last_segment (e := f.edge) reaching.reached
                obtain ⟨_,_,first,atEntry,_⟩ := Receive.direct_call_exec (dest := 0x405e40)
                  callSrc.endpoint.refined.machine callOn (by rw [panic]; decide +kernel)
                  (by rw [panic]; decide +kernel) (ran ▸ called)
                have all : ∀ x ∈ (pre ++ [f.edge]) ++ mid, MachineInv x.before := fun x mem' =>
                  machines qPast x (by rw [cut]; simpa using mem')
                exact (reply_panic_cannot_return_on kept (h := pre ++ [f.edge])
                  (by simpa using reaching) all bodyPath held first atEntry on ret).elim
  exact go _ rfl inv q atP zone

end ProvableZdr.Gate.Proof
