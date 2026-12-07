import ProvableZdr.Llama2c.ChatLoop.Prompt.LocalLoad

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs Musl.Stdio

structure OutsideInput (m : KernelData) (sp p : Musl.Stdio.Ptr) (n : Nat) : Prop where
  stack : Apart m p n (Prompt.base sp) 3648
  file : Apart m p n stdin 232
  buffer : Apart m p n ReadLine.buffer 1024

/-- A static word apart from chat's stack and the two mutable stdin objects
    survives the hardware CALL, the full public read and the caller's strip. -/
theorem userStatic {again v m a user session H files phase o rs w p bits}
    (args : ReadArgs (userSite again) v m a.caller) (room : Prompt.Room m (word v 4))
    (away : OutsideInput m (word v 4) p (bits/8)) (dst : Fgets.dest a.caller=word v 4+656)
    (low : p.toNat+bits/8≤Memory.userLimit) (cap : user.length≤510) (fileRoom : Fgets.LineRoom a.caller a.caller.mem)
    (ready : (Fgets.promptSpec user).pre a a.caller.args a.caller.mem)
    (post : (Fgets.promptSpec user).post a o rs)
    (trim : Trimmed (userSite again) o (Fgets.dest a.caller) user w session H files phase) :
    memLoad (userResult again o (Fgets.dest a.caller) user) p bits=memLoad m p bits := by
  let sp := word v 4
  have frame : KeptBytes m a.caller.mem (readWrites (userSite again) v) := args.mem ▸ readFrame _ v m
  have atDepth : a.caller.rsp-176=Prompt.base sp+BitVec.ofNat 64 1144 := by rw [args.rsp]; unfold Prompt.base sp; bv_omega
  have stk := room.apartOut away.stack 1144 184 (by decide) (by decide)
  have userDst := room.apartOut away.stack (1328+656) 512 (by decide) (by decide)
  rw [Prompt.offset sp 656] at userDst
  change Fgets.dest a.caller=sp+BitVec.ofNat 64 656 at dst
  rw [←dst] at userDst
  have geom : ReadAreas a.caller p (bits/8) := by
    refine ⟨?_,?_,Apart.of_space' frame.space away.file,Apart.of_space' frame.space away.buffer,Apart.of_space' frame.space userDst⟩
    · rw [atDepth]; exact (room.sub 1144 184 (by decide) (by decide)).ofSpace frame.space
    · rw [atDepth]; exact Apart.of_space' frame.space stk
  have spill := room.apartOut away.stack 1320 8 (by decide) (by decide)
  rw [show Prompt.base sp+BitVec.ofNat 64 1320=sp-8 by unfold Prompt.base; bv_omega] at spill
  have saved := room.apartOut away.stack (1328+16) 8 (by decide) (by decide)
  rw [Prompt.offset sp 16] at saved
  have entered := frame.load (n:=bits) low (fun r hr => by
    cases again with
    | false =>
      rcases List.mem_cons.mp hr with rfl|hr
      · exact saved
      · obtain rfl := List.mem_singleton.mp hr; exact spill
    | true => obtain rfl := List.mem_singleton.mp hr; exact spill)
  have middle := keptLoad (bits:=bits) (geom.keeps fileRoom cap) low ready post
  have view := (promptSpace ready post).trans frame.space
  have endByte := room.apartOut away.stack (1328+(656+user.length)) 1 (by omega) (by decide)
  rw [Prompt.offset sp (656+user.length),BitVec.ofNat_add] at endByte
  have ptr : sp+(BitVec.ofNat 64 656+BitVec.ofNat 64 user.length)=Fgets.dest a.caller+BitVec.ofNat 64 user.length := by
    rw [dst]; unfold sp; bv_omega
  rw [ptr] at endByte
  apply (trim.writes.load low ?_).trans (middle.trans entered)
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · rw [(userStack args ready post trim).1]; exact Apart.of_space' view spill
  · obtain rfl := List.mem_singleton.mp hr; exact Apart.of_space' view endByte

end ProvableZdr.Llama2c.ChatLoop.Guide
