import ProvableZdr.Llama2c.Musl.Stdio.WriterHeadroom
import ProvableZdr.Llama2c.Musl.Stdio.WriteInvFields

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- A writer returning a positive byte count has re-established the full
output window. The paired store places wpos at buf and wend at buf+buf_size. -/
theorem WriteRequest.Post.fullWindow {a o rs} (post : WriteRequest.Post a o rs) (r : WriteRequest.Ready a) (nz : word o.values 0≠0) :
    field o.store (WriteRequest.file a.caller) 32 64-field o.store (WriteRequest.file a.caller) 40 64=
      field o.store (WriteRequest.file a.caller) 96 64 := by
  have entry := (post.boundary r).2.1
  obtain ⟨_,_,_,_,_,_,v,_,_,_,_,_,_,_,_,back⟩ := post
  have success : ¬Musl.ErrorResult (word v 0) := fun err => nz (back.result.trans (ite_eq_left err))
  obtain ⟨m,fr,_,_,store⟩ := back.store
  rw [ite_eq_right success] at store
  have view := fr.space.trans (back.frame.space.symm.trans entry)
  have acc := WriteRequest.fileAccessOfSpace r.input.access view
  have win := WriteRequest.completedReset (c:=a.caller) acc
  have size := WriteRequest.resetOther (c:=a.caller) acc (.inr rfl) 96 64 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [store,win.end_,win.pos,size]; bv_omega

theorem WriterCase.fullWindow {first a o rs} (ready_ : ready first a) (body : post first a o rs) (nz : word o.values 0≠0) :
    field o.store (word (caller first a).args 7) 32 64-field o.store (word (caller first a).args 7) 40 64=
      field o.store (word (caller first a).args 7) 96 64 := by
  cases first with
  | false => exact WriteRequest.Post.fullWindow body ready_ nz
  | true =>
    change StdoutWrite.Post _ _ _ at body
    obtain ⟨_,before,_,tid,raw,k,m,inner,mid,_,_,_,io,child,writer,ax,store⟩ := body
    have full := writer.fullWindow (ready_.child _ _ _ _ _ io _ child).1 (fun zero => nz (ax.trans zero))
    change field o.store (word a.caller.args 7) 32 64-field o.store (word a.caller.args 7) 40 64=field o.store (word a.caller.args 7) 96 64
    rw [store,←child.file]; exact full

end ProvableZdr.Llama2c.Musl.Stdio
