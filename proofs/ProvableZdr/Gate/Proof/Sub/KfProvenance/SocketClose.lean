import ProvableZdr.Gate.Proof.Sub.KfProvenance.ClosePaths
import ProvableZdr.Gate.Proof.Sub.KfProvenance.TruncateClose
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LoadClose
import ProvableZdr.Gate.Contracts.Cleanup.SiteOrigin

/-! # The cleanup close wrapper cannot release the boot socket -/

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Sub.Kept Sub.Pid1FdSources

private def entryPCs := [ReleasePC.cleanup,ReleasePC.overflowCleanup,ReleasePC.launchReturn]

private theorem entry_pc {s} (entry : Cleanup.CleanupEntry s) : s.RIP.toNat ∈ entryPCs := by
  rcases entry.2 with pc | pc | ⟨pc,_⟩ <;> simp [entryPCs,pc]

private theorem before_entry {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x400000) :
    ∀ e ∈ h, ¬ Cleanup.CleanupEntry e.before := by
  have shown := Control.activeContext on.1 on.2
  have ip : (ThreadContext.capture s).RIP.toNat = 0x400000 := pc
  rcases lastSet inv src _ shown with unmoved | ⟨pre,x,tail,cut,set,how,_⟩
  · intro e mem entry
    have ctx := Option.some.inj ((Control.activeContext entry.1.1 entry.1.2).symm.trans (unmoved e mem).1)
    have loc : e.before.RIP.toNat = s.RIP.toNat := congrArg (fun c : ThreadContext => c.RIP.toNat) ctx
    have hit := entry_pc entry
    rw [loc,pc] at hit
    exact absurd hit (by decide +kernel)
  · exfalso
    obtain ⟨_,prior⟩ := inv_at inv cut
    have old := src_at src cut
    have step := step_at inv cut
    by_cases own : OwnRun x
    · obtain ⟨j,dx,sel⟩ := own
      exact own_not_entry prior (Pid1FdSources.parts_of_src old) sel (dx ▸ step) set ip
    · obtain ⟨frame,_⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers prior old.machine step
        (fun i dx sel => own ⟨i,dx,sel⟩)
      rcases frame.visible _ set with prev | ⟨task,entry,v,found,carries,eq⟩
      · exact (how.resolve_left own) prev
      · exact complete_not_entry old.machine found carries v (by rw [← eq]; exact ip)

private abbrev bootCloses : Row := privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ActivationRows
  ProvableZdr.Gate.Proof.Sub.Pid1FdSources.early

private theorem boot_close_not_cleanup {h s w ctx caller} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (ip : ctx.RIP.toNat = 0x400232) (which : caller = 0x400a6c ∨ caller = 0x4005cb)
    (chain : [caller] <+: callSites h) (owner : siteAt h s = .cleanup) : False := by
  have live : ∃ p ∈ bootCloses.live, onSpan h ctx p := ⟨⟨0x400220,0x400234,[caller]⟩,
    by rcases which with rfl | rfl <;> decide,by change 0x400220 ≤ ctx.RIP.toNat; omega,
    by change ctx.RIP.toNat ≤ 0x400234; omega,chain⟩
  obtain ⟨pre,e,_,rest,i,cut,prior,_,sel,anchor,_,_,stay,_⟩ := Row.holds_of_regs _
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ActivationRows ProvableZdr.Gate.Proof.Sub.Pid1FdSources.closed)
    (by intro p bad; cases bad) rfl (by intro p bad; cases bad) inv (Pid1FdSources.parts_of_src src)
      (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) _ here live
  rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have pc : e.before.RIP.toNat = 0x400000 := Nat.le_antisymm hi lo
    rcases Cleanup.reached_cleanup_site inv owner with atS | ⟨g,x,t,_,sp,_,atX,_⟩
    · have eq := Here.unique (here_capture atS.1) here
      have loc : s.RIP.toNat = 0x400232 := (congrArg (fun c : ThreadContext => c.RIP.toNat) eq).trans ip
      exact absurd (loc ▸ entry_pc atS) (by decide +kernel : 0x400232 ∉ entryPCs)
    · have mem : x ∈ pre ++ e :: rest := cut ▸ sp ▸ List.mem_append_right _ List.mem_cons_self
      rcases List.mem_append.mp mem with before | later
      · exact before_entry prior (src_at src cut) sel pc x before atX
      rcases List.mem_cons.mp later with rfl | later
      · exact absurd (pc ▸ entry_pc atX) (by decide +kernel : 0x400000 ∉ entryPCs)
      obtain ⟨l,r,split⟩ := List.append_of_mem later
      have hit := entry_pc atX
      have reached : ∀ n ∈ entryPCs, ReleasePC.reached n = true := by decide +kernel
      obtain ⟨p,member,pos⟩ := stay l x r split _ (here_capture atX.1) (reached _ hit)
      have away : ∀ n ∈ entryPCs, ∀ p ∈ bootCloses.live ++ bootCloses.anchors, p.has n = false := by decide +kernel
      exact Bool.noConfusion ((away _ hit p member).symm.trans (has_of_on pos))
  · cases bad

/-- Every cleanup close on the pre-activation path has an argument distinct from socket fd 1. -/
theorem cleanup_close_ne_one (bss : BssFdStepSrc) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (owner : siteAt h s = .cleanup) (early : ¬ Activated h)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 3) :
    ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat ≠ 1 := by
  have row := (complete_row src.machine (Option.get_mem call.present) (.inl (Cleanup.phase_of_pending call)) 0).1
  rw [nr] at row
  have unique : ∀ r ∈ Coverage.syscallRows, r.2 = 3 → r.1 = 0x400232 := by decide +kernel
  have ip := unique _ row rfl
  have here := here_pending call
  rcases close_callers inv src here ip with ⟨c,chain⟩ | chain | chain | chain
  · by_cases stop : c = .stopLoop ∨ c = .stopFile
    · exact (early (activated_at_stop_close bss inv src here ip (by
        rcases stop with rfl | rfl
        · exact .inl chain
        · exact .inr chain))).elim
    · obtain ⟨pre,e,tail,_,_,cut,prior,old,on,loc,_⟩ := c.at_issue inv src here ip chain
      have active := activated_on_arm prior old (here_capture on)
        ((privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LoadClose ProvableZdr.Gate.Proof.Sub.Pid1FdSources.arm_load_live)
          (c := c) (by cases c <;> first | decide | exact (stop (by decide)).elim) loc)
      obtain ⟨x,mem,act⟩ := active
      exact (early ⟨x,cut ▸ List.mem_append_left _ mem,act⟩).elim
  · exact truncate_close_ne_one (ctx := Pid1Prov.savedIssueContext call.entry) inv src here ip chain early
  · exact (boot_close_not_cleanup inv src here ip (.inl rfl) chain owner).elim
  · exact (boot_close_not_cleanup inv src here ip (.inr rfl) chain owner).elim

end ProvableZdr.Gate.Proof.Sub.KfProvenance
