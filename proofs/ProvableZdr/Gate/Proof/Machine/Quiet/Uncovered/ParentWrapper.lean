import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadCall

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86Proofs CallSetup Pid1Entries Census

private def interiors := ReleasePC.readWrapper.tail ++ ReleasePC.writeWrapper.tail
private def prefixes : List Nat := [0x4000c0, 0x4000c3, 0x4000c6, 0x4000c9,
  0x400160, 0x400163, 0x400166, 0x400169]

private theorem row_frame {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (row : GateEffectSite) (pc : s.RIP = row.pc)
    (noMem : ∀ st, WriteCensus.effectNoMemWrites (row.effect st) = true)
    (free : ∀ st, Component.reg 7 ∉ (row.effect st).components ∧
      Component.reg 6 ∉ (row.effect st).components ∧ Component.reg 2 ∉ (row.effect st).components)
    (target : BitVec 64) (rip : ∀ st, (row.effect st).rip = target) :
    u.RIP = target ∧ u.external = s.external ∧
      ∀ r ∈ [X86.Syntax.Reg.rdi,.rsi,.rdx], u.regValue r = s.regValue r := by
  obtain ⟨eff,ext⟩ := Pid1Entries.plain row inv.endpoint.refined.machine sel pc run noMem
  refine ⟨eff.rip.trans (rip _), ext, ?_⟩
  intro r mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact eff.agrees.agree (.reg 7) (free _).1 rfl
  · exact eff.agrees.agree (.reg 6) (free _).2.1 rfl
  · exact eff.agrees.agree (.reg 2) (free _).2.2 rfl

private theorem interior_sources {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (at_ : u.RIP.toNat ∈ interiors) : s.RIP.toNat ∈ prefixes := by
  set_option maxRecDepth 65536 in
  have sweep : All.allEntries.all (intoOk prefixes interiors) = true := by decide +kernel
  set_option maxRecDepth 65536 in
  have calls : All.allEntries.all (callOk interiors) = true := by decide +kernel
  rcases into_genS _ _ sweep calls (by decide +kernel) inv src sel run on at_ with hit | ⟨f,tail,head,call,dest⟩
  · exact hit
  rcases readCall_continuation (head ▸ List.mem_cons_self) call with ⟨_, pc⟩ | ⟨_, pc⟩
  all_goals rw [dest,pc] at at_; exact absurd at_ (by decide)

/-- Each register instruction inside the read or write wrapper keeps its
arguments and bytes and advances the original, still-unentered syscall witness. -/
theorem wrapper_interior {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (on : Control.selected u)
    (target : u.RIP.toNat ∈ ReleasePC.readWrapper.tail ++ ReleasePC.writeWrapper.tail) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have source := interior_sources inv src sel run on target
  have frame : u.external = s.external ∧ (∀ r ∈ [X86.Syntax.Reg.rdi,.rsi,.rdx], u.regValue r = s.regValue r) ∧
      (u.RIP.toNat ∈ ReleasePC.readWrapper → s.RIP.toNat ∈ ReleasePC.readWrapper) ∧
      (u.RIP.toNat ∈ ReleasePC.writeWrapper → s.RIP.toNat ∈ ReleasePC.writeWrapper) := by
    simp only [prefixes, List.mem_cons, List.mem_nil_iff, or_false] at source
    rcases source with pc | pc | pc | pc | pc | pc | pc | pc
    · have rip : s.RIP = 0x4000c0 := BitVec.toNat_inj.mp pc
      obtain ⟨next, ext, regs⟩ := row_frame inv sel run F4000c0.row4000c0 rip
        (fun _ => rfl) (fun _ => of_decide_eq_true rfl) 0x4000c3 (fun _ => rfl)
      exact ⟨ext, regs, by rw [rip,next]; decide, by rw [rip,next]; decide⟩
    · have rip : s.RIP = 0x4000c3 := BitVec.toNat_inj.mp pc
      obtain ⟨next, ext, regs⟩ := row_frame inv sel run F4000c0.row4000c3 rip
        (fun _ => rfl) (fun _ => of_decide_eq_true rfl) 0x4000c6 (fun _ => rfl)
      exact ⟨ext, regs, by rw [rip,next]; decide, by rw [rip,next]; decide⟩
    · have rip : s.RIP = 0x4000c6 := BitVec.toNat_inj.mp pc
      obtain ⟨next, ext, regs⟩ := row_frame inv sel run F4000c0.row4000c6 rip
        (fun _ => rfl) (fun _ => of_decide_eq_true rfl) 0x4000c9 (fun _ => rfl)
      exact ⟨ext, regs, by rw [rip,next]; decide, by rw [rip,next]; decide⟩
    · have rip : s.RIP = 0x4000c9 := BitVec.toNat_inj.mp pc
      obtain ⟨next, ext, regs⟩ := row_frame inv sel run F4000c0.row4000c9 rip
        (fun _ => rfl) (fun _ => of_decide_eq_true rfl) 0x4000ce (fun _ => rfl)
      exact ⟨ext, regs, by rw [rip,next]; decide, by rw [rip,next]; decide⟩
    · have rip : s.RIP = 0x400160 := BitVec.toNat_inj.mp pc
      obtain ⟨next, ext, regs⟩ := row_frame inv sel run F400160.row400160 rip
        (fun _ => rfl) (fun _ => of_decide_eq_true rfl) 0x400163 (fun _ => rfl)
      exact ⟨ext, regs, by rw [rip,next]; decide, by rw [rip,next]; decide⟩
    · have rip : s.RIP = 0x400163 := BitVec.toNat_inj.mp pc
      obtain ⟨next, ext, regs⟩ := row_frame inv sel run F400160.row400163 rip
        (fun _ => rfl) (fun _ => of_decide_eq_true rfl) 0x400166 (fun _ => rfl)
      exact ⟨ext, regs, by rw [rip,next]; decide, by rw [rip,next]; decide⟩
    · have rip : s.RIP = 0x400166 := BitVec.toNat_inj.mp pc
      obtain ⟨next, ext, regs⟩ := row_frame inv sel run F400160.row400166 rip
        (fun _ => rfl) (fun _ => of_decide_eq_true rfl) 0x400169 (fun _ => rfl)
      exact ⟨ext, regs, by rw [rip,next]; decide, by rw [rip,next]; decide⟩
    · have rip : s.RIP = 0x400169 := BitVec.toNat_inj.mp pc
      obtain ⟨next, ext, regs⟩ := row_frame inv sel run F400160.row400169 rip
        (fun _ => rfl) (fun _ => of_decide_eq_true rfl) 0x40016e (fun _ => rfl)
      exact ⟨ext, regs, by rw [rip,next]; decide, by rw [rip,next]; decide⟩
  obtain ⟨ext, args, read, write⟩ := frame
  let e := Edge.mk s (.run i) u es
  have bounds := (show ∀ n ∈ interiors, quietPC n = true ∧ n ∈ ReleasePC.readWrapper ++ ReleasePC.writeWrapper
    by decide) _ target
  have owner := siteAt_snoc_none (h := h) (e := e) (enterSite_none_of_quiet bounds.1)
  have fr : WrapperFrame installed h e :=
    ⟨args, fun _ _ => by simp only [e,memory,ext], fun _ live => by
      change SessionFd.live _ installed u; cases s; cases u; cases ext; exact live,
      owner, quiet.2.2.2.2, quiet.2.2.1, quiet.1⟩
  have fresh := (show ∀ n ∈ prefixes, n ∉ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites
    by decide) _ source
  obtain ⟨task, found, phase⟩ := (privconst% ProvableZdr.Gate.Proof.Successor
    ProvableZdr.Gate.Proof.Successor.selected_task) on
  have early (issued : Edge) : wireSyscallEntry issued e = false := by
    simp [wireSyscallEntry,e,found,phase,Task.Phase.syscallEntry?]
  have wire := inv.endpoint.refined.wire hist
  exact at_wrapper inv hist on quiet bounds.2
    (wire.readWrapper.advance fr (fun _ => sel) read (fun _ _ => fresh) early)
    (wire.writeWrapper.advance fr (fun _ => sel) write (fun _ _ => fresh) early)
    (by simp only [memory,ext])

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
