import ProvableZdr.Llama2c.ChatLoop.Prompt.StickyLayout
import ProvableZdr.Llama2c.ChatLoop.Prompt.Repeated
import ProvableZdr.Llama2c.ChatLoop.Output.Balance

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio

private theorem scratchAt {v m c} (args : ReadArgs .again v m c) :
    FgetsSticky.scratch c=Prompt.base (word v 4)+BitVec.ofNat 64 1200 := by
  unfold FgetsSticky.scratch Prompt.base; rw [args.rsp]; bv_omega

private theorem pushAt (sp : Ptr) : Prompt.base sp+BitVec.ofNat 64 1320 = sp-8 := by
  unfold Prompt.base; bv_omega

/-- Derive the public EOF input from the caller before CALL. The same chat
    region supplies all outer and nested slots and separates them from stdin. -/
theorem stickyPre {s H files v m c} (args : ReadArgs .again v m c)
    (inv : StdioInv s (FileHeap.owns H) files .eof m) (quiet : NoArmedTimer m)
    (room : Prompt.Room m (word v 4)) (whole : StackApart m files [(Prompt.base (word v 4),3648)])
    (file : FileAccess m stdin)
    (globals : ∀ r ∈ Refill.globalWords, Apart m r.1 (r.2/8) stdin Musl.Stdio.fileBytes)
    (streams : ∀ p, (p=stdout ∨ p=stderr ∨ ∃ f ∈ files, f.ptr=p) → Apart m p Musl.Stdio.fileBytes stdin Musl.Stdio.fileBytes) :
    (FgetsSticky.spec s H files).pre c c.args c.mem := by
  let sp := word v 4
  have frame : KeptBytes m c.mem [(sp-8,8)] := args.mem ▸ KeptBytes.store _ _ _
  have sub (off : Nat) (len : Nat) (fits : off+len≤3648) (pos : 0<len) :
      StackApart m files [(Prompt.base sp+BitVec.ofNat 64 off,len)] := by
    refine ⟨?_,?_⟩
    · intro r hr w hw; obtain rfl := List.mem_singleton.mp hw
      exact room.apartOut (whole.cells r hr _ (.head _)) off len fits pos
    · intro p hp w hw; obtain rfl := List.mem_singleton.mp hw
      exact room.apartOut (whole.streams p hp _ (.head _)) off len fits pos
  have call := sub 1320 8 (by decide) (by decide)
  rw [pushAt] at call
  have atEntry := inv.afterStack frame call
  have scratch := sub 1200 128 (by decide) (by decide)
  have region := room.sub 1200 128 (by decide) (by decide)
  rw [← scratchAt args] at scratch region
  obtain ⟨_,eq⟩ := frame.eq
  exact ⟨⟨⟨rfl,rfl⟩,FgetsSticky.layout args.canReturn args.stream args.size atEntry (region.ofSpace frame.space)
    (WriteRequest.fileAccessOfSpace file frame.space) (scratch.restrict frame.space (fun _ h => h))
    (fun r hr => Apart.of_space' frame.space (globals r hr)) (fun p hp => Apart.of_space' frame.space (streams p hp)),atEntry⟩,
    by rw [eq]; exact quiet⟩

/-- Separation from the nested frames and stdin suffices for every load
    across the hardware CALL and the whole public sticky return. -/
private theorem stable {c v m p n} (args : ReadArgs .again v m c)
    (room : Prompt.Room m (word v 4))
    (scratch : Apart m p n (Prompt.base (word v 4)+BitVec.ofNat 64 1200) 128)
    (file : Apart m p n stdin Musl.Stdio.fileBytes) :
    ∀ w ∈ [(word v 4-8,8)] ++ FgetsSticky.writes c, Apart m p n w.1 w.2 := by
  have front : KeptBytes m c.mem [(word v 4-8,8)] := args.mem ▸ KeptBytes.store _ _ _
  have region := room.sub 1200 128 (by decide) (by decide)
  have small := region.apartOut scratch 120 8 (by decide) (by decide)
  have addr : Prompt.base (word v 4)+BitVec.ofNat 64 1200+BitVec.ofNat 64 120=word v 4-8 := by
    unfold Prompt.base; bv_omega
  rw [addr] at small
  rw [← scratchAt args] at region scratch
  intro w hw
  rcases List.mem_append.mp hw with push|callee
  · obtain rfl := List.mem_singleton.mp push; exact small
  · apply Apart.of_space' front.space.symm
    exact FgetsSticky.outside (region.ofSpace front.space) (Apart.of_space' front.space scratch)
      (Apart.of_space' front.space file) w callee

/-- Even the write to the stdin FILE at EOF leaves both stdout and stderr
    cursors unchanged. The return consumes no previously reserved bytes. -/
theorem stickyReadCharge {s H files v m c o} (args : ReadArgs .again v m c)
    (room : Prompt.Room m (word v 4)) (whole : StackApart m files [(Prompt.base (word v 4),3648)])
    (inv : StdioInv s (FileHeap.owns H) files .eof m)
    (streams : ∀ p, (p=stdout ∨ p=stderr ∨ ∃ f ∈ files, f.ptr=p) → Apart m p Musl.Stdio.fileBytes stdin Musl.Stdio.fileBytes)
    (post : FgetsSticky.Result c s H files o) : outputUsed s o.store=outputUsed s c.mem := by
  have push : KeptBytes m c.mem [(word v 4-8,8)] := args.mem ▸ KeptBytes.store _ _ _
  have frame := push.trans post.frame
  have sep (p : Ptr) (h : p=stdout ∨ p=stderr) :=
    stable args room (p:=p) (n:=Musl.Stdio.fileBytes)
      (room.apartOut (whole.streams p (h.elim (fun y => .inr (.inl y)) (fun y => .inr (.inr (.inl y)))) _ (.head _))
        1200 128 (by decide) (by decide))
      (streams p (h.elim Or.inl (fun y => .inr (.inl y))))
  obtain ⟨_,eq⟩ := frame.eq
  have writtenEq : written s o.store=written s m := by rw [eq]; rfl
  obtain ⟨_,eqPush⟩ := push.eq
  have pushWritten : written s c.mem=written s m := by rw [eqPush]; rfl
  have single (p : Ptr) (h : p=stdout ∨ p=stderr) (w : Range) (hw : w∈[(word v 4-8,8)]) :=
    sep p h w (List.mem_append_left _ hw)
  unfold outputUsed
  rw [pushWritten,Musl.Stdio.KeptBytes.pending push inv.staticOut (single _ (.inl rfl)),
    Musl.Stdio.KeptBytes.pending push inv.staticErr (single _ (.inr rfl)),writtenEq,Musl.Stdio.KeptBytes.pending frame inv.staticOut (sep _ (.inl rfl)),
    Musl.Stdio.KeptBytes.pending frame inv.staticErr (sep _ (.inr rfl))]

set_option maxRecDepth 10000 in
theorem afterSticky {s H files v m c o w sys user} (g : BeforeUser true v m sys) (args : ReadArgs .again v m c)
    (post : FgetsSticky.Result c s H files o) (stack : word w 4=word v 4) (direction : w[22]=v[22])
    (old : CString m (word v 4+656) user) (fit : user.length≤510) :
    Prompt.Entry .repeatUser w o.store ∧ Prompt.Sources .repeatUser w o.store sys user ∧
      ∀ off : Nat, off+8≤2320 → memLoad o.store (word w 4+BitVec.ofNat 64 off) 64=memLoad m (word v 4+BitVec.ofNat 64 off) 64 := by
  let sp := word v 4
  have push : KeptBytes m c.mem [(sp-8,8)] := args.mem ▸ KeptBytes.store _ _ _
  have frame := push.trans post.frame
  have localApart (off len : Nat) (end_ : off+len≤2320) (pos : 0<len) :
      ∀ r ∈ [(sp-8,8)] ++ FgetsSticky.writes c, Apart m (sp+BitVec.ofNat 64 off) len r.1 r.2 := by
    apply stable args g.room
    · exact Prompt.offset sp off ▸ g.room.apartAt (1328+off) len 1200 128 (by omega) (by decide) pos (by decide) (by omega)
    · exact (Prompt.offset sp off ▸ g.room.apartOut g.inputs.file (1328+off) len (by omega) pos).symm
  have saved (off : Nat) (fit : off+8≤2320) := frame.load (n:=64)
    (Prompt.offset sp off ▸ g.room.readAt (1328+off) 8 (by omega) (by decide)).1 (localApart off 8 fit (by decide))
  have static {p bits} (range : OutsideInput m sp p (bits/8)) (low : p.toNat+bits/8≤Memory.userLimit) :=
    frame.load (n:=bits) low (stable args g.room
      (g.room.apartOut range.stack 1200 128 (by decide) (by decide)) range.file)
  have text := Trinkle.unchangedString old frame (localApart 656 _ (by omega) (Nat.succ_pos _))
  have ready := repeatAfterRead g stack direction frame.space fit text saved (fun _ _ => static)
  exact ⟨ready.1,ready.2,fun off h => by rw [stack]; exact saved off h⟩

end ProvableZdr.Llama2c.ChatLoop.Guide
