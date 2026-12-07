import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ActiveWords

/-! # Locating the activation before a measured row and excluding the boot closes -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Sub.Kept

/-- If neither an anchor nor its suffix runs the ACTIVE store, any activation
in the endpoint history belongs to the prefix before that anchor. -/
theorem activated_before_row {h pre : List Edge} {e : Edge} {rest L} (cut : h = pre ++ e :: rest)
    (pc : e.before.RIP ≠ 0x400b56) (away : ∀ p ∈ L, p.has 0x400b56 = false)
    (stay : ∀ g x tail, rest = g ++ x :: tail → StaysOn L (pre ++ e :: g) x.before)
    (act : Activated h) : Activated pre := by
  obtain ⟨x,mem,⟨i,dx⟩,sel,ip⟩ := act
  rw [cut,List.mem_append] at mem
  rcases mem with early | later
  · exact ⟨x,early,⟨i,dx⟩,sel,ip⟩
  rcases List.mem_cons.mp later with rfl | tailMem
  · exact (pc ip).elim
  obtain ⟨g,t,sp⟩ := List.append_of_mem tailMem
  obtain ⟨p,member,pos⟩ := stay g x t sp _ (here_capture sel)
    (by change ReleasePC.reached x.before.RIP.toNat = true; rw [ip]; decide +kernel)
  have hit := has_of_on pos
  change p.has x.before.RIP.toNat = true at hit
  rw [ip] at hit
  change p.has 0x400b56 = true at hit
  rw [away p member] at hit
  contradiction

private theorem entry_before_activation {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x400000) : ¬ Activated h := by
  have shown := Control.activeContext on.1 on.2
  have ip : (ThreadContext.capture s).RIP.toNat = 0x400000 := pc
  rcases lastSet inv src _ shown with unmoved | ⟨pre,x,tail,cut,set,how,_⟩
  · rintro ⟨e,mem,⟨i,dx⟩,sel,_⟩
    exact (unmoved e mem).2 ⟨i,dx,sel⟩
  · exfalso
    obtain ⟨_,prior⟩ := inv_at inv cut
    have old := src_at src cut
    have step := step_at inv cut
    by_cases own : OwnRun x
    · obtain ⟨j,dx,sel⟩ := own
      exact own_not_entry prior (parts_of_src old) sel (dx ▸ step) set ip
    · obtain ⟨frame,_⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers prior old.machine step
        (fun i eq sel => own ⟨i,eq,sel⟩)
      rcases frame.visible _ set with prev | ⟨task,entry,v,found,carries,eq⟩
      · exact (how.resolve_left own) prev
      · exact complete_not_entry old.machine found carries v (by rw [← eq]; exact ip)

private def early : Row where
  anchors := [Span.at 0x400000]
  live := [⟨0x400003,0x40000a,[]⟩,⟨0x400980,0x4009a4,[]⟩,⟨0x4009b5,0x400ac9,[]⟩,
    ⟨0x400510,0x4005e5,[]⟩,⟨0x400370,0x400388,[]⟩,⟨0x400390,0x4003a8,[]⟩,
    ⟨0x4000c0,0x4000d0,[0x4009e9]⟩,⟨0x4000c0,0x4000d0,[0x400a4b]⟩,
    ⟨0x400220,0x400234,[0x400a6c]⟩,⟨0x4002e0,0x400308,[0x400a7a]⟩,
    ⟨0x4001c0,0x4001dc,[0x400518]⟩,⟨0x4001e0,0x4001f5,[0x400542]⟩,
    ⟨0x400160,0x400170,[0x40057f]⟩,⟨0x4000c0,0x4000d0,[0x4005ab]⟩,
    ⟨0x400220,0x400234,[0x4005cb]⟩]

set_option maxRecDepth 20000 in
private theorem closed : early.closed = true := by kept_closed early

/-- Both the marker close and the heartbeat close precede activation. -/
theorem boot_close_before_activation {h s w ctx caller} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (ip : ctx.RIP.toNat = 0x400232) (site : caller = 0x400a6c ∨ caller = 0x4005cb)
    (chain : [caller] <+: callSites h) : ¬ Activated h := by
  have live : ∃ p ∈ early.live, onSpan h ctx p := ⟨⟨0x400220,0x400234,[caller]⟩,
    by rcases site with rfl | rfl <;> decide,by change 0x400220 ≤ ctx.RIP.toNat; omega,
    by change ctx.RIP.toNat ≤ 0x400234; omega,chain⟩
  obtain ⟨pre,e,_,rest,i,cut,prior,_,sel,anchor,_,_,stay,_⟩ := Row.holds_of_regs _ closed
    (by simp [early]) rfl (by simp [early]) inv (parts_of_src src) (fun sp => parts_of_src (src_at src sp)) _ here live
  rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have pc : e.before.RIP.toNat = 0x400000 := Nat.le_antisymm hi lo
    intro act
    exact entry_before_activation prior (src_at src cut) sel pc (activated_before_row cut
      (fun eq => by rw [eq] at pc; contradiction) (L := early.live ++ early.anchors) (by decide) stay act)
  · cases bad

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
