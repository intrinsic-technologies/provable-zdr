import ProvableZdr.Llama2c.ChatLoop.Prompt.SystemBuffer
import ProvableZdr.Llama2c.ChatLoop.Prompt.RouteEncode

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs Musl.Stdio

abbrev userResult (again : Bool) (o : Output Value KernelData Reg.count) (p : Musl.Stdio.Ptr) (user : List UInt8) :=
  LineCall.finished (userSite again) o.values o.store p user

theorem userStack {again v m a user session H files phase o rs w}
    (args : ReadArgs (userSite again) v m a.caller)
    (ready : (Fgets.promptSpec user).pre a a.caller.args a.caller.mem)
    (post : (Fgets.promptSpec user).post a o rs)
    (trim : Trimmed (userSite again) o (Fgets.dest a.caller) user w session H files phase) :
    word o.values 4=word v 4 ∧ word w 4=word v 4 ∧
      Memory.space (userResult again o (Fgets.dest a.caller) user)=Memory.space m := by
  have sp : word o.values 4=word v 4 := by apply (Fgets.prompt_bytes post).1.2.1.trans; rw [args.rsp]; bv_omega
  exact ⟨sp,trim.rsp.trans sp,trim.writes.space.trans ((promptSpace ready post).trans (args.mem ▸ (readFrame _ v m).space))⟩

/-- The user read and the caller's length and trim code keep each live saved
    word before the user buffer, apart from the first read's pointer at +16. -/
theorem userLocal {again v m a user session H files phase o rs w}
    (args : ReadArgs (userSite again) v m a.caller) (room : Prompt.Room m (word v 4))
    (inputs : InputApart m (word v 4)) (dst : Fgets.dest a.caller=word v 4+656)
    (cap : user.length≤510) (fileRoom : Fgets.LineRoom a.caller a.caller.mem)
    (ready : (Fgets.promptSpec user).pre a a.caller.args a.caller.mem)
    (post : (Fgets.promptSpec user).post a o rs)
    (trim : Trimmed (userSite again) o (Fgets.dest a.caller) user w session H files phase)
    (off : Nat) (fits : off+8≤656) (separate : again=false → off+8≤16 ∨ 24≤off) :
    memLoad (userResult again o (Fgets.dest a.caller) user) (word w 4+BitVec.ofNat 64 off) 64 =
      memLoad m (word v 4+BitVec.ofNat 64 off) 64 := by
  let sp := word v 4
  obtain ⟨outSp,endSp,_⟩ := userStack args ready post trim
  have geo := localAreas args room inputs dst off 8 (by decide) fits
  have rd := room.readAt (1328+off) 8 (by omega) (by decide)
  rw [Prompt.offset sp off] at rd
  have frame : KeptBytes m a.caller.mem (readWrites (userSite again) v) := args.mem ▸ readFrame _ v m
  have push := room.apartAt (1328+off) 8 1320 8 (by omega) (by decide) (by decide) (by decide) (by omega)
  rw [Prompt.offset sp off,show Prompt.base sp+BitVec.ofNat 64 1320=sp-8 by unfold Prompt.base; bv_omega] at push
  have entered := frame.load (n:=64) rd.1 (fun r hr => by
    cases again with
    | false =>
      rcases List.mem_cons.mp hr with rfl|hr
      · have sep := separate rfl
        have apart := room.apartAt (1328+off) 8 (1328+16) 8 (by omega) (by decide) (by decide) (by decide) (by omega)
        rw [Prompt.offset sp off,Prompt.offset sp 16] at apart; exact apart
      · obtain rfl := List.mem_singleton.mp hr; exact push
    | true => obtain rfl := List.mem_singleton.mp hr; exact push)
  have mid := keptLoad (bits:=64) (geo.keeps fileRoom cap) rd.1 ready post
  have view := (promptSpace ready post).trans frame.space
  have apart := room.apartAt (1328+off) 8 (1328+(656+user.length)) 1
    (by omega) (by omega) (by decide) (by decide) (by omega)
  rw [Prompt.offset sp off,Prompt.offset sp (656+user.length)] at apart
  have ptr : sp+BitVec.ofNat 64 (656+user.length)=Fgets.dest a.caller+BitVec.ofNat 64 user.length := by
    rw [dst,BitVec.ofNat_add]; unfold sp; bv_omega
  rw [ptr] at apart
  rw [endSp]
  apply (trim.writes.load rd.1 ?_).trans (mid.trans entered)
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · rw [outSp]; exact Apart.of_space' view push
  · obtain rfl := List.mem_singleton.mp hr; exact Apart.of_space' view apart

end ProvableZdr.Llama2c.ChatLoop.Guide
