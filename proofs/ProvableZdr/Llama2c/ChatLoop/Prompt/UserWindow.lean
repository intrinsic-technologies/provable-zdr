import ProvableZdr.Llama2c.ChatLoop.Prompt.UserReady

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs Musl.Stdio

private theorem inside {m n files sp W} (whole : StackApart m files [(Prompt.base sp,3648)])
    (view : Memory.space n=Memory.space m) (parts : ∀ p len, Apart n p len (Prompt.base sp) 3648 →
      ∀ r∈W, Apart n p len r.1 r.2) : StackApart n files W :=
  ⟨fun cell present => parts _ _ (Apart.of_space' view (whole.cells cell present _ (.head _))),
   fun p present => parts _ _ (Apart.of_space' view (whole.streams p present _ (.head _)))⟩

theorem readWindowAt {s v m files} {a : Fgets.Prompt} {body : List UInt8} (args : ReadArgs s v m a.caller) (room : Prompt.Room m (word v 4))
    (whole : StackApart m files [(Prompt.base (word v 4),3648)]) (off : Nat) (dst : Fgets.dest a.caller=word v 4+BitVec.ofNat 64 off)
    (fit : off+512≤2320)
    (fits : body.length≤510) :
    StackApart a.caller.mem files [(word v 4-8,8),(Fgets.dest a.caller+BitVec.ofNat 64 body.length,1)] := by
  have view := args.mem ▸ (readFrame s v m).space
  have frame := room.ofSpace (k':=a.caller.mem) view
  apply inside whole view
  intro p len sep r member
  rcases List.mem_cons.mp member with rfl|tail
  · have ret := frame.apartOut sep 1320 8 (by decide) (by decide)
    exact (show Prompt.base (word v 4)+BitVec.ofNat 64 1320=word v 4-8 by unfold Prompt.base; bv_omega) ▸ ret
  · obtain rfl := List.mem_singleton.mp tail
    have last := frame.apartOut sep (1328+(off+body.length)) 1 (by omega) (by decide)
    rw [Prompt.offset (word v 4) (off+body.length)] at last
    have addr : word v 4+BitVec.ofNat 64 (off+body.length)=Fgets.dest a.caller+BitVec.ofNat 64 body.length := by
      rw [dst,BitVec.ofNat_add]; bv_omega
    exact addr ▸ last

theorem readWindow {s v m files} {a : Fgets.Prompt} {body : List UInt8} (args : ReadArgs s v m a.caller) (room : Prompt.Room m (word v 4))
    (whole : StackApart m files [(Prompt.base (word v 4),3648)]) (dst : Fgets.dest a.caller=word v 4+656)
    (fits : body.length≤510) :
    StackApart a.caller.mem files [(word v 4-8,8),(Fgets.dest a.caller+BitVec.ofNat 64 body.length,1)] :=
  readWindowAt args room whole 656 dst (by decide) fits

theorem renderedWindow {m n sp files} (site : Prompt.Site) (len : Nat) (room : Prompt.Room n sp)
    (whole : StackApart m files [(Prompt.base sp,3648)]) (view : Memory.space n=Memory.space m)
    (pos : 0<len) (fits : len≤1152) :
    StackApart n files (Prompt.Encode.renderWrites site sp len++[(sp-8,8)]) := by
  apply inside whole view
  intro p k sep r member
  have before := Prompt.outside room sep site
  have push := before (sp-8,8) (List.mem_append_right _ (.head _))
  rcases List.mem_append.mp member with render|call
  · rcases List.mem_append.mp render with setup|outputs
    · exact before _ setup
    · rcases List.mem_cons.mp outputs with rfl|tail
      · exact Prompt.offset sp 1168 ▸ room.apartOut sep (1328+1168) len (by omega) pos
      · obtain rfl := List.mem_singleton.mp tail
        simpa only [BitVec.add_zero] using room.apartOut sep 0 Musl.Fmt.sprintfFrame (by decide) (by decide)
  · obtain rfl := List.mem_singleton.mp call; exact push

theorem userRenderSize (site : Prompt.Site) {sys user : List UInt8} (sf : sys.length≤510) (uf : user.length≤510) :
    (site.format.render (Prompt.firstArg site sys user) user).length+1≤1152 := by
  cases site <;> simp [Prompt.Site.format,Prompt.firstArg,Formats.rendered_size] <;> omega

end ProvableZdr.Llama2c.ChatLoop.Guide
