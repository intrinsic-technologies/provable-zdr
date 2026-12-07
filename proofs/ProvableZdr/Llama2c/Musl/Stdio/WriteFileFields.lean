import ProvableZdr.Llama2c.Musl.Stdio.WriterFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev fileWrites (c : Call) : List Range := [(file c,4),(file c+56,8),(file c+32,16)]
noncomputable abbrev preciseWrites (c : Call) := ranges c (spills c)++errnoRanges c++fileWrites c

theorem Returned.precise {c v m o} (r : Returned c v m o) : KeptBytes m o.store (replyWrites v m++fileWrites c) := by
  obtain ⟨mid,fr,_,_,store⟩ := r.store
  rw [store]; split
  · let mark := memStore mid (file c) (memLoad mid (file c) 32 ||| 32)
    let base := memStore mark (file c+56) (0 : Ptr)
    exact fr.trans (((KeptBytes.store mid (file c) (memLoad mid (file c) 32 ||| 32)).trans
      (KeptBytes.store mark (file c+56) (0 : Ptr))).trans (KeptBytes.store base (file c+32) (0 : BitVec 128)))
  · let buf := field mid (file c) 88 64
    let end_ := field mid (file c) 96 64+buf
    exact fr.trans (((KeptBytes.refl mid [(file c,4)]).trans (KeptBytes.store mid (file c+56) buf)).trans
      (KeptBytes.store _ (file c+32) (Towrite.writePair end_ buf)))

/-- Protect individual FILE fields as well as caller memory. The FILE changes
are confined to its flags, write base, write position and write end. -/
theorem Post.precise {a o rs} (p : Post a o rs) (ready : Ready a) (q : Ptr) (n : Nat)
    (low : q.toNat+n/8≤Memory.userLimit) (away : ∀ w∈preciseWrites a.caller, Apart a.caller.mem q (n/8) w.1 w.2) :
    memLoad o.store q n=memLoad a.caller.mem q n := by
  obtain ⟨before,_,tid,raw,k,resumed,v,_,cur,phase,_,effect,restore,_,live,back⟩ := p
  have kframe := effect.frame
  have pre := phase.memory (phase.current.symm.trans cur)
  have after := restore.memory (kframe.1.trans cur)
  have selected : k.currentSpace?=before.external.currentSpace? := by
    simp only [KernelData.currentSpace?,kframe.2.2.2.2.2.2,KernelData.space?,kframe.2.2.1]
  have hs := after.1.trans (selected.trans pre.1)
  have hb := after.2.trans (kframe.2.2.2.2.1.trans pre.2)
  have view := (congrArg (·.getD {}) hs).trans (frame a.caller).space
  have range := ready.scratch.replyRanges live.sp (congrArg Prod.fst live.controls) hs hb
  have end_ := back.precise.load (a:=q) (n:=n) low (fun w hw => by
    apply Apart.of_space' view; apply away
    rcases List.mem_append.mp hw with scratch|stream
    · exact List.mem_append_left _ (List.mem_append_right _ (range w scratch))
    · exact List.mem_append_right _ stream)
  exact end_.trans ((Musl.memLoad_of_memory hs hb q n).trans ((frame a.caller).load low
    (fun w hw => away w (List.mem_append_left _ (List.mem_append_left _ hw)))))

theorem Post.readField {a o rs} (p : Post a o rs) (r : Ready a) (off : Nat) (which : off=8 ∨ off=16)
    (tls : ∀ w∈errnoRanges a.caller, Apart a.caller.mem (file a.caller+BitVec.ofNat 64 off) 8 w.1 w.2) :
    field o.store (file a.caller) off 64=field a.caller.mem (file a.caller) off 64 := by
  have bound : off+8≤fileBytes := by rcases which with rfl|rfl <;> decide
  apply p.precise r _ _ (r.input.access.readAt off 8 bound (by decide)).1
  intro w hw
  rcases List.mem_append.mp hw with outside|inside
  · rcases List.mem_append.mp outside with spill|err
    · obtain ⟨pair,_,rfl⟩ := List.mem_map.mp spill
      exact (r.input.access.apartFrame (r.input.apart pair.1) off 8 bound (by decide)).symm
    · exact tls w err
  · simp only [fileWrites,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl|rfl|rfl
    · simpa using r.input.access.apartAt off 8 0 4 bound (by decide) (by decide) (by decide) (.inr (by omega))
    · exact r.input.access.apartAt off 8 56 8 bound (by decide) (by decide) (by decide) (.inl (by omega))
    · exact r.input.access.apartAt off 8 32 16 bound (by decide) (by decide) (by decide) (.inl (by omega))

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
