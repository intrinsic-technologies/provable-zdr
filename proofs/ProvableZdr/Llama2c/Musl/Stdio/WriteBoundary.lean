import ProvableZdr.Llama2c.Musl.Stdio.WriteCall

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

noncomputable def footprint (c : Call) : List Range :=
  ranges c (spills c) ++ errnoRanges c ++ [(file c,232)]

/-- The caller can keep any disjoint stack word or FILE field across the
entire write, including kernel entry, tty output, errno handling and return. -/
theorem Post.boundary {a o rs} (post : Post a o rs) (ready : Ready a) :
    a.caller.Returns o ∧ Memory.space o.store=Memory.space a.caller.mem ∧ NoArmedTimer o.store ∧
    ∀ (p : Ptr) (n : Nat), p.toNat+n/8≤Memory.userLimit →
      (∀ r∈footprint a.caller, Apart a.caller.mem p (n/8) r.1 r.2) →
      memLoad o.store p n=memLoad a.caller.mem p n := by
  let c := a.caller
  obtain ⟨before,ans,tid,raw,k,resumed,v,_,cur,phase,_,effect,restore,_,live,done_⟩ := post
  have kframe := effect.frame
  have current := kframe.1.trans cur
  have beforeMem := phase.memory (phase.current.symm.trans cur)
  have afterMem := restore.memory current
  have selected : k.currentSpace?=before.external.currentSpace? := by
    simp only [KernelData.currentSpace?,kframe.2.2.2.2.2.2,KernelData.space?,kframe.2.2.1]
  have hs := afterMem.1.trans (selected.trans beforeMem.1)
  have hb := afterMem.2.trans (kframe.2.2.2.2.1.trans beforeMem.2)
  have view : Memory.space resumed=Memory.space c.mem := (congrArg (·.getD {}) hs).trans (frame c).space
  have quiet := phase.noArmedTimer ready.env.afterSpills.2.2.2.2
  have still : NoArmedTimer k := by cases effect <;> exact quiet
  have finished : NoArmedTimer o.store := by
    obtain ⟨b,eq⟩ := done_.frame.eq
    rw [eq]; exact restore.noArmedTimer still
  refine ⟨done_.abi,done_.frame.space.trans view,finished,?_⟩
  intro p n low apart
  have range := ready.scratch.replyRanges live.sp (congrArg Prod.fst live.controls) hs hb
  have last := done_.frame.load (a:=p) (n:=n) low (fun r mem => by
    apply Apart.of_space' view
    apply apart r
    rcases List.mem_append.mp mem with rmem|filemem
    · exact List.mem_append_left _ (List.mem_append_right _ (range r rmem))
    · exact List.mem_append_right _ filemem)
  exact last.trans ((Musl.memLoad_of_memory hs hb p n).trans ((frame c).load low
    (fun r hr => apart r (List.mem_append_left _ (List.mem_append_left _ hr)))))

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest

