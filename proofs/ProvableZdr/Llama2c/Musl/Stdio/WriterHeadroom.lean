import ProvableZdr.Llama2c.Musl.Stdio.ExitFileInv
import ProvableZdr.Llama2c.Musl.Stdio.OutputHeadroom

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev outputUsed (s : Session) (m : KernelData) := written s m+pending m stdout+pending m stderr

theorem OutputRetained.cost {s fs k m ws p n} (g : OutputRetained k p fs ws) (which : p=stdout ∨ p=stderr)
    (load : ∀ q bits, q.toNat+bits/8≤Memory.userLimit → (∀ w∈ws, Apart k q (bits/8) w.1 w.2) → memLoad m q bits=memLoad k q bits)
    (target : written s m+pending m p≤written s k+pending k p+n) : outputUsed s m≤outputUsed s k+n := by
  have same {q : Ptr} (mem : q∈[stdout,stderr]) (ne : q≠p) : pending m q=pending k q := by
    have bound : q.toNat+fileBytes≤Memory.userLimit := by
      rcases List.mem_cons.mp mem with rfl|h; decide; obtain rfl := List.mem_singleton.mp h; decide
    have eq (off : Nat) (fit : off+8≤fileBytes) : field m q off 64=field k q off 64 := by
      have addr := toNat_add_ofNat bound (show off<fileBytes by omega)
      apply load _ _ (by rw [addr]; omega)
      intro w hw; exact ((g.other q mem ne w hw).symm.sub bound (by rw [addr]; omega) (by rw [addr]; omega)).symm
    unfold pending; rw [eq 40 (by decide),eq 56 (by decide)]
  unfold outputUsed
  rcases which with rfl|rfl
  · rw [same (q:=stderr) (by decide) (by decide)]; omega
  · rw [same (q:=stdout) (by decide) (by decide)]; omega

theorem WriteRequest.Post.cost {a o rs s fs kind tty} (post : WriteRequest.Post a o rs) (r : WriteRequest.Ready a)
    (g : WriteRequest.Persistent a s fs) (rep : FileRep a.caller.mem (WriteRequest.file a.caller) kind)
    (which : kind=.stdout ∨ kind=.stderr) (found : a.caller.mem.tty? s.pty=some tty) :
    outputUsed s o.store≤outputUsed s a.caller.mem+(WriteRequest.count a.caller).toNat := by
  apply g.other.cost g.output (post.boundary r).2.2.2
  have limit := post.budget g.tty found
  unfold WriteRequest.byteCount at limit; rw [WriteRequest.bufferedCount rep] at limit
  rw [(post.stream r rep which g.err).2]; omega

theorem StdoutWrite.Post.cost {a o rs s fs tty} (post : StdoutWrite.Post a o rs) (r : StdoutWrite.Ready a)
    (g : StdoutWrite.Persistent a s fs) (found : a.caller.mem.tty? s.pty=some tty) :
    outputUsed s o.store≤outputUsed s a.caller.mem+(word a.caller.args 2).toNat := by
  obtain ⟨_,before,_,tid,raw,k,m,inner,mid,_,_,_,io,sub,body,_,store⟩ := post
  have ttys := (sub.kernel io r.window).2.2
  have writtenEq : written s inner.mem=written s a.caller.mem := by unfold written KernelData.tty?; rw [ttys]
  have pendingEq : pending inner.mem (word a.caller.args 7)=pending a.caller.mem (word a.caller.args 7) := by
    unfold pending; rw [sub.field io r g.stack 40 64 (by decide) (by decide) (by decide) (by decide),
      sub.field io r g.stack 56 64 (by decide) (by decide) (by decide) (by decide)]
  have limit : outputUsed s inner.mem≤outputUsed s a.caller.mem+0 := g.other.cost (.inl g.output) (sub.prefixLoad io r.window)
    (by rw [writtenEq,pendingEq]; omega)
  have tty : inner.mem.tty? s.pty=some tty := by unfold KernelData.tty?; rw [ttys]; exact found
  have file : WriteRequest.file inner=word a.caller.args 7 := sub.file
  have rep := sub.stream io r g.stack
  have cost := body.cost (r.child _ _ _ _ _ io _ sub).1 (g.regular _ _ _ _ _ io _ sub) (file ▸ rep) (.inl rfl) tty
  rw [store]; change outputUsed s mid.store≤outputUsed s inner.mem+(word inner.args 2).toNat at cost
  rw [sub.count] at cost; omega

theorem WriterCase.cost {first a s H fs phase o rs} (r : ready first a) (p : post first a o rs) (g : Persistent first a s fs)
    (inv : StdioInv s (FileHeap.owns H) fs phase (caller first a).mem) :
    outputUsed s o.store≤outputUsed s (caller first a).mem+(word (caller first a).args 2).toNat := by
  obtain ⟨tty,found,_⟩ := inv.queue
  cases first with
  | false =>
    change WriteRequest.Persistent _ _ _ at g
    rcases g.output with eq|eq
    · exact WriteRequest.Post.cost p r g (eq ▸ inv.staticOut) (.inl rfl) found
    · exact WriteRequest.Post.cost p r g (eq ▸ inv.staticErr) (.inr rfl) found
  | true => exact StdoutWrite.Post.cost p r g found

end ProvableZdr.Llama2c.Musl.Stdio
