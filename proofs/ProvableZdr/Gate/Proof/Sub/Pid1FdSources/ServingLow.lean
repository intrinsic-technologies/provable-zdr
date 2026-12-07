import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.AfterAnchor
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LoadLedger
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LowByteStep

/-! # Slots zero and one throughout the serving loop -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude
open CallSetup Census Sub.Kept Sub.Pid1OpenSites PipeSlots Sub.MTruncate

structure ServingLow (h : List Edge) (s : KernelState) : Prop where
  zero : (pid1FdLedger h 0).isSome = true
  one : (pid1FdLedger h 1).isSome = true
  words : LowBytes s

/-- A word close cannot select either of the two boot descriptors if the low
byte was at least two when its caller loaded the argument. -/
private theorem close_bound {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (path : StaysOn (armPath.live ++ armPath.anchors) h s)
    (old : ∀ {g x rest v}, h = g ++ x :: rest → Invariant installed g x.before v →
      SourceFacts g x.before → Control.selected x.before →
      (∃ p ∈ armPath.live, onSpan g (ThreadContext.capture x.before) p) → LowBytes x.before)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 3) :
    2 ≤ ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat := by
  let ctx := Pid1Prov.savedIssueContext call.entry
  have found := Option.get_mem call.present
  have phase := Cleanup.phase_of_pending call
  have covered := (complete_row src.machine found (.inl phase) 0).1
  rw [nr] at covered
  have classified : ∀ r ∈ Coverage.syscallRows, r.2 = 3 → r.1 = 0x400232 := by decide +kernel
  have pc : ctx.RIP.toNat = 0x400232 := classified _ covered rfl
  have here : Here s ctx := .inr ⟨call.task,call.entry,found,.inl phase,rfl⟩
  obtain ⟨c,mem,chain⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LoadClose
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.arm_close_caller) pc (path ctx here (by rw [pc]; decide +kernel))
  obtain ⟨g,x,rest,v,a,cut,prior,source,on,load,addr,reg,_⟩ := WordClose.at_issue c inv src here pc chain
  have safe := old cut prior source on ((privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LoadClose
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.arm_load_live) mem load)
  change 2 ≤ ((ctx.get .rdi).setWidth 32).toNat
  have narrow (x : BitVec 32) : (x.signExtend 64).setWidth 32 = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_signExtend, hi]
    omega
  rw [reg,narrow]
  exact safe.word on addr

/-- The two slots survive each pass of the record loop, including failed pipe
allocations. The induction recovers a close operand at its earlier load even
though the intervening clear already erased its dword. -/
theorem serving_low_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w ctx}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (site : ∃ p ∈ armPath.live, onSpan h ctx p) : ServingLow h s := by
  generalize len : h.length = n
  induction n using Nat.strongRecOn generalizing h s w ctx with
  | ind n ih =>
    obtain ⟨g,e,_,rest,i,cut,prior,run,on,anchor,_,_,stays,_⟩ :=
      Row.holds_of_regs _ armPath_closed (by simp [armPath]) rfl (by simp [armPath])
        inv (parts_of_src src) (fun sp => parts_of_src (src_at src sp)) ctx here site
    rcases anchor with ⟨_,p,m,lo,hi,_⟩ | ⟨p,empty,_⟩
    · obtain rfl := List.mem_singleton.mp m
      have init : e.before.RIP = 0x400b56 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
      have room := activation_room_of_agreement agree inv src cut run on init
      refine after_anchor inv cut ⟨room.zero,room.one,activated_low prior (src_at src cut) on init (run ▸ step_at inv cut)⟩ ?_
      intro pre x post sp previous
      have split : h = (g ++ e :: pre) ++ x :: post := by simp [cut,sp]
      obtain ⟨v,before⟩ := inv_at inv split
      have old := src_at src split
      have step := step_at inv split
      obtain ⟨_,after,_⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
        ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src split
      have path : StaysOn (armPath.live ++ armPath.anchors) (g ++ e :: pre) x.before := stays pre x post sp
      have bound := close_bound before old path (by
        intro g' y rest' v' cut' before' old' sel live
        have len' : g'.length < n := by rw [← len,split,cut']; simp
        exact (ih _ len' before' old' (here_capture sel) live rfl).words)
      have keep (k : Nat) (small : k ≤ 1) (held : (pid1FdLedger (g ++ e :: pre) k).isSome = true) :
          (pid1FdLedger ((g ++ e :: pre) ++ [x]) k).isSome = true := by
        apply held_step_of_agreement agree before old step _ held
        intro call nr
        have := bound call nr
        omega
      refine ⟨keep 0 (by decide) previous.zero,keep 1 (by decide) previous.one,?_⟩
      apply lowBytes_step_of_agreement agree bss before old step after.endpoint.refined.machine _ previous.zero previous.one previous.words
      intro _ _ sel pc
      have rip : (ThreadContext.capture x.before).RIP.toNat = 0x4000a7 := congrArg BitVec.toNat pc
      obtain ⟨p,mem,lp,hp,_⟩ := path _ (here_capture sel) (by rw [rip]; decide +kernel)
      have away : ∀ p ∈ armPath.live ++ armPath.anchors, p.has 0x4000a7 = false := by decide +kernel
      have yes := Span.has_iff.mpr (rip ▸ And.intro lp hp)
      rw [away _ mem] at yes
      contradiction
    · cases empty

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
