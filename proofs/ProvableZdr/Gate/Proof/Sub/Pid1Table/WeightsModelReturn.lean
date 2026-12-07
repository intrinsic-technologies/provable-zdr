import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsModelSite
import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude X86Proofs
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1FdSources X86

/-- The successful return from the model close must pass the state-3 store. -/
private def ModelReturn (h : List Edge) (ctx : ThreadContext) : Prop :=
  (ctx.RIP = 0x400234 ∧ [0x4032ad] <+: callSites h ∧ ctx.get .rax = 0) ∨
  (ctx.RIP = 0x4032b2 ∧ ctx.get .rax = 0) ∨
  (ctx.RIP = 0x4032b5 ∧ (StatusFlags.ofRFLAGS ctx.RFLAGS).SF = false) ∨ ctx.RIP = 0x4032bb

private theorem at_model_reply {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (event : ClosedSlot 2 ⟨s,d,u,es⟩)
    (site : [0x4032ad] <+: callSites h) :
    ∀ ctx, Here u ctx → ModelReturn (h ++ [⟨s,d,u,es⟩]) ctx := by
  obtain ⟨a,rfl,call,_,_,ip,_,_⟩ := close_site_of_event inv src event
  obtain ⟨c,seen,pid,nr,_,value⟩ := event
  obtain ⟨r,ran,done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen pid
  rw [nr] at ran
  obtain ⟨_,tasks,_,v,out⟩ := Files.close_dispatch_tables src.machine.sockets ran
  have quiet t (got : r.kernel.task? pid1 = some t) := inv.endpoint.pid1Quiet.not_pending
    (by simpa only [KernelData.task?,tasks] using got)
  have reported := Files.quiet_reply_result seen pid out quiet done_
  have zero : v = 0 := BitVec.eq_of_toInt_eq (Option.some.inj (reported.symm.trans value))
  obtain ⟨user,rax,_,_⟩ := Cleanup.completed_reply_value out quiet done_
  obtain ⟨t,found,phase⟩ := Option.map_eq_some_iff.mp user
  have old := Option.get_mem call.present
  have carries : Coverage.Carries call.task.phase call.entry := .inl (Cleanup.phase_of_pending call)
  obtain ⟨frame,_⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers inv src.machine step (fun i hd => by cases hd)
  rintro ctx (shown | ⟨task,entry,hit,carried,rfl⟩)
  · have cap : ThreadContext.capture u = ctx := by
      by_cases cur : u.external.current = some pid1
      · simpa [Control.scrubContext,found,phase,cur,guard,pure,bind,Option.bind] using shown
      · simp [Control.scrubContext,found,phase,cur,guard,failure,Alternative.failure,bind,Option.bind] at shown
    rcases frame.visible ctx shown with was | ⟨t0,ent,q,was,prior,rfl⟩
    · exact (not_carries_of_shown was old carries).elim
    · obtain rfl := Option.some.inj (was.symm.trans old)
      cases carries_inj prior carries
      have rip := (complete_row src.machine was prior q).2
      rw [ip] at rip
      refine .inl ⟨BitVec.eq_of_toNat_eq rip,?_,cap ▸ rax.trans zero⟩
      rw [callSites_quiet (fun y mem => by obtain rfl := List.mem_singleton.mp mem; rintro ⟨i,eq,_⟩; cases eq)]
      exact site
  · obtain rfl := Option.some.inj (hit.symm.trans found)
    rw [phase] at carried
    rcases carried with no | ⟨_,no⟩ | ⟨_,no⟩ <;> cases no

private theorem return_idle {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (idle : ∀ i, d = .run i → ¬ Control.selected s)
    (old : ∀ ctx, Here s ctx → ModelReturn h ctx) :
    ∀ ctx, Here u ctx → ModelReturn (h ++ [⟨s,d,u,es⟩]) ctx := by
  obtain ⟨frame,_⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers inv src.machine step idle
  have none {t entry} (was : s.external.task? pid1 = some t) (carries : Coverage.Carries t.phase entry) : False := by
    have pc := old _ (.inr ⟨t,entry,was,carries,rfl⟩)
    have row := (complete_row src.machine was carries 0).1
    have away : ∀ r ∈ Coverage.syscallRows, r.1 ∉ [0x400234,0x4032b2,0x4032b5,0x4032bb] := by decide +kernel
    apply away _ row
    change (Pid1Prov.savedIssueContext entry).RIP.toNat ∈ _
    rcases pc with ⟨ip,_⟩ | ⟨ip,_⟩ | ⟨ip,_⟩ | ip <;> rw [ip] <;> decide
  rintro ctx (showing | ⟨t,entry,got,phase,rfl⟩)
  · rcases frame.visible ctx showing with shown | ⟨t,entry,v,was,carried,_⟩
    · unfold ModelReturn
      rw [callSites_quiet (fun y mem => by obtain rfl := List.mem_singleton.mp mem; rintro ⟨i,eq,sel⟩; exact idle i eq sel)]
      exact old ctx (.inl shown)
    · exact (none was carried).elim
  · obtain ⟨t,was,carried⟩ := frame.carries t entry got phase
    exact (none was carried).elim

private theorem return_own {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (old : ModelReturn h (ThreadContext.capture s)) (beforeStore : s.RIP ≠ 0x4032bb) :
    ∀ ctx, Here u ctx → ModelReturn (h ++ [⟨s,.run i,u,es⟩]) ctx := by
  have next {ctx : ThreadContext} (here : Here u ctx) (row : Pid1Phase.RunRow s u) :
      ctx = ThreadContext.capture u := here_selected ⟨row.current.trans on.1,row.task ▸ on.2⟩ here
  intro ctx here
  rcases old with ⟨ip,site,zero⟩ | ⟨ip,zero⟩ | ⟨ip,sgn⟩ | ip
  · change s.RIP = 0x400234 at ip
    obtain ⟨row,_,ret,dest⟩ := F400220.step400234 inv on ip run
    obtain ⟨f,rest,head,top⟩ := PhaseLoops.ret_topS inv src on ret
    obtain ⟨_,_,_,cont⟩ := frame_fn inv (head ▸ List.mem_cons_self)
    have flow := selected_top_frame_flow inv (Pid1FdSources.parts_of_src src)
      (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) on (by rw [ip]; decide +kernel) head
    have caller : Sub.Pid1Stack.callPC f = 0x4032ad := by
      obtain ⟨xs,eq⟩ := site
      simp only [callSites,head,List.map_cons,List.cons_append,List.nil_append,List.cons.injEq] at eq
      exact eq.1.symm
    have continuations : successors.all (fun p => p.1 != 0x4032ad ||
        match p.2 with | .call _ n => n == 0x4032b2 | _ => false) = true := by decide +kernel
    have after : u.RIP.toNat = 0x4032b2 := by
      rw [dest,top,cont]
      have checked := List.all_eq_true.mp continuations _ flow
      simpa only [caller,bne_self_eq_false,Bool.false_or,beq_iff_eq] using checked
    rw [next here row]
    exact .inr (.inl ⟨BitVec.eq_of_toNat_eq after,
      (reg_kept (pc := 0x400234) (reg := .rax) (by decide +kernel) inv on (congrArg BitVec.toNat ip) run).trans zero⟩)
  · change s.RIP = 0x4032b2 at ip
    change s.regValue .rax = 0 at zero
    obtain ⟨row,_,dest,_,_⟩ := F4011a0P08.step4032b2 inv on ip run
    have sign : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax &&& s.regValue .rax).msb :=
      (F4011a0P08.row4032b2.step inv.endpoint.refined.machine on ip run).1.flags.2.2.2.2.1
    rw [next here row]
    rw [zero,BitVec.and_self] at sign
    exact .inr (.inr (.inl ⟨dest,sign.trans (by decide)⟩))
  · change s.RIP = 0x4032b5 at ip
    obtain ⟨row,_,_⟩ := F4011a0P08.step4032b5 inv on ip run
    obtain ⟨_,_,_,dest⟩ := Receive.jumpForm_step_exact (.jcc32 8 0x2522) inv.endpoint.refined.machine on
      (by rw [ip]; decide) (by rw [ip]; decide) (by rw [ip]; decide +kernel) run
    change u.RIP = if condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else _ at dest
    change condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false at sgn
    rw [next here row]
    rw [sgn,ip] at dest
    exact .inr (.inr (.inr dest))
  · exact (beforeStore ip).elim

/-- Leaving the model close's return path requires executing the state-3 store. -/
theorem state_store_before_leaving_model_close {h s w pre x tail} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (off : s.RIP ∉ [0x400234,0x4032b2,0x4032b5,0x4032bb])
    (cut : h = pre ++ x :: tail) (event : ClosedSlot 2 x) (site : [0x4032ad] <+: callSites pre) :
    ∃ e ∈ tail, OwnRun e ∧ e.before.RIP = 0x4032bb := by
  obtain ⟨_,prior⟩ := inv_at inv cut
  have after := at_model_reply prior (src_at src cut) (step_at inv cut) event site
  have path := (last_segment (cut ▸ inv.reached)).2
  let base := pre ++ [x]
  have eq : h = base ++ tail := by simpa [base] using cut
  rw [eq] at inv src
  change ∀ ctx, Here x.after ctx → ModelReturn base ctx at after
  have drive {g t rest final} (walk : DispatcherPath t rest final)
      (iv : Invariant installed (g ++ rest) final w) (sf : SourceFacts (g ++ rest) final)
      (selected : Control.selected final) (endPC : final.RIP ∉ [0x400234,0x4032b2,0x4032b5,0x4032bb])
      (pos : ∀ ctx, Here t ctx → ModelReturn g ctx) :
      ∃ e ∈ rest, OwnRun e ∧ e.before.RIP = 0x4032bb := by
    induction walk generalizing g with
    | @nil k =>
      have atEnd := pos _ (here_capture selected)
      exfalso
      apply endPC
      rcases atEnd with ⟨ip,_⟩ | ⟨ip,_⟩ | ⟨ip,_⟩ | ip <;>
        change k.RIP = _ at ip <;> rw [ip] <;> decide
    | @cons t d u es rest s st allowed walk ih =>
      let e : Edge := ⟨t,d,u,es⟩
      by_cases store : OwnRun e ∧ t.RIP = 0x4032bb
      · exact ⟨e,List.mem_cons_self,store⟩
      obtain ⟨_,first⟩ := inv_at iv (pre := g) (tail := rest) rfl
      have facts := src_at sf (pre := g) (tail := rest) rfl
      have next : ∀ ctx, Here u ctx → ModelReturn (g ++ [e]) ctx := by
        by_cases own : OwnRun e
        · obtain ⟨i,eq,active⟩ := own
          change d = .run i at eq
          subst d
          exact return_own first facts active st (pos _ (here_capture active))
            (fun ip => store ⟨⟨i,rfl,active⟩,ip⟩)
        · exact return_idle first facts st (fun i eq active => own ⟨i,eq,active⟩) pos
      obtain ⟨z,mem,hit⟩ := ih (g := g ++ [e]) (by simpa [e] using iv) (by simpa [e] using sf) selected endPC next
      exact ⟨z,List.mem_cons_of_mem _ mem,hit⟩
  exact drive path inv src on off after

end ProvableZdr.Gate.Proof.Sub.Pid1Table
