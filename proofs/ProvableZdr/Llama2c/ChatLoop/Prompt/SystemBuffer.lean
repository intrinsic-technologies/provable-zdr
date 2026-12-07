import ProvableZdr.Llama2c.ChatLoop.Prompt.ReadLocals
import ProvableZdr.Llama2c.ChatLoop.Prompt.ReadGame
import ProvableZdr.Llama2c.Musl.Fn.TrinkleSift

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs Musl.Stdio

/-- The local at RSP+16 is kept through the complete public user fgets,
    using the actual FILE, buffer, destination and nested stack geometry. -/
theorem userWord {s v m a body} (args : ReadArgs s v m a.caller)
    (room : Prompt.Room m (word v 4)) (inputs : InputApart m (word v 4))
    (dst : Fgets.dest a.caller=word v 4+656) (cap : body.length≤510)
    (fileRoom : Fgets.LineRoom a.caller a.caller.mem) : KeepWord a body (word v 4+16) := by
  have kept := (localAreas args room inputs dst 16 8 (by decide) (by decide)).keeps fileRoom cap
  exact ⟨kept.stack,kept.nested,kept.output⟩

/-- The first user's actual fgets and chat's LF overwrite keep the preceding
    system prompt through its NUL. The first template can test that same byte. -/
theorem systemAfterUser {a : Fgets.Prompt} {v m sys user session H files phase o rs w}
    (args : ReadArgs .first v m a.caller) (room : Prompt.Room m (word v 4))
    (inputs : InputApart m (word v 4)) (system : CString m (word v 4+144) sys)
    (sysFit : sys.length≤510) (userFit : user.length≤510) (fileRoom : Fgets.LineRoom a.caller a.caller.mem)
    (ready : (Fgets.promptSpec user).pre a a.caller.args a.caller.mem)
    (post : (Fgets.promptSpec user).post a o rs)
    (result : Trimmed .first o (Fgets.dest a.caller) user w session H files phase) :
    CString (LineCall.finished .first o.values o.store (Fgets.dest a.caller) user) (word w 4+144) sys := by
  let sp := word v 4
  have dst : Fgets.dest a.caller=sp+656 := args.buffer
  have pushAddr : Prompt.base sp+BitVec.ofNat 64 1320=sp-8 := by unfold Prompt.base; bv_omega
  have scratch := room.apartAt (1328+144) (sys.length+1) 1320 8 (by omega) (by decide) (by omega) (by decide) (by omega)
  rw [Prompt.offset sp 144,pushAddr] at scratch
  have slot := room.apartAt (1328+144) (sys.length+1) (1328+16) 8 (by omega) (by decide) (by omega) (by decide) (by omega)
  rw [Prompt.offset sp 144,Prompt.offset sp 16] at slot
  have frame : KeptBytes m a.caller.mem (readWrites .first v) := args.mem ▸ readFrame .first v m
  have entered := Trinkle.unchangedString system frame (fun r hr => by
    rcases List.mem_cons.mp hr with rfl|hr
    · exact slot
    · obtain rfl := List.mem_singleton.mp hr; exact scratch)
  have areas := localAreas args room inputs dst 144 (sys.length+1) (by omega) (by omega)
  have returned := keptText entered (areas.keeps fileRoom userFit) ready post
  have abi := (Fgets.prompt_bytes post).1
  have sp' : word o.values 4=sp := by apply abi.2.1.trans; rw [args.rsp]; unfold sp; bv_omega
  have mem : Memory.space o.store=Memory.space m := (promptSpace ready post).trans frame.space
  have nul := room.apartAt (1328+144) (sys.length+1) (1328+(656+user.length)) 1
    (by omega) (by omega) (by omega) (by decide) (by omega)
  rw [Prompt.offset sp 144,Prompt.offset sp (656+user.length)] at nul
  have byte : sp+BitVec.ofNat 64 (656+user.length)=Fgets.dest a.caller+BitVec.ofNat 64 user.length := by
    rw [dst,BitVec.ofNat_add]; bv_omega
  rw [byte] at nul
  rw [result.rsp,sp']
  apply Trinkle.unchangedString returned result.writes
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · rw [sp']; exact Apart.of_space' mem scratch
  · obtain rfl := List.mem_singleton.mp hr; exact Apart.of_space' mem nul

end ProvableZdr.Llama2c.ChatLoop.Guide
