import ProvableZdr.Llama2c.Musl.Stdio.ReadFileKernelFrame
import ProvableZdr.Llama2c.Musl.Stdio.RefillInv

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Physical separation for an update to one regular FILE. The selected
FILE's next and previous links remain live even when its cursors change. -/
structure RegularRetained (k : KernelData) (selected : Ptr) (files : List OpenFileSlot) (writes : List Range) : Prop where
  distinct : selected≠stdin ∧ selected≠stdout ∧ selected≠stderr
  globals : ∀ r ∈ Refill.globalWords, ∀ w ∈ writes, Apart k r.1 (r.2/8) w.1 w.2
  other : ∀ p, (p=stdin ∨ p=stdout ∨ p=stderr ∨ ∃ f ∈ files, f.ptr=p) → p≠selected →
    ∀ w ∈ writes, Apart k p fileBytes w.1 w.2
  links : ∀ f ∈ files, ∀ off ∈ ([104,112] : List Nat), ∀ w ∈ writes,
    Apart k (f.ptr+BitVec.ofNat 64 off) 8 w.1 w.2

theorem preserveRegular {k m selected files writes s H phase}
    (inv : StdioInv s (FileHeap.owns H) files phase k) (g : RegularRetained k selected files writes)
    (view : Memory.space m=Memory.space k) (kernel : ReadFile.KernelFrame k m)
    (load : ∀ p bits, p.toNat+bits/8≤Memory.userLimit → (∀ w ∈ writes, Apart k p (bits/8) w.1 w.2) → memLoad m p bits=memLoad k p bits)
    (stream : ∀ {kind}, FileRep k selected kind → FileRep m selected kind) :
    StdioInv s (FileHeap.owns H) files phase m := by
  have same {p kind} (f : FileRep k p kind) (sel : p≠selected)
      (member : p=stdin ∨ p=stdout ∨ p=stderr ∨ ∃ f ∈ files, f.ptr=p)
      (off bits : Nat) (nz : 0<bits/8) (hi : off+bits/8≤fileBytes) : field m p off bits=field k p off bits := by
    have low := f.readable.1
    have addr := toNat_add_ofNat low (show off<fileBytes by omega)
    apply load _ _ (by rw [addr]; omega)
    intro w hw
    exact ((g.other p member sel w hw).symm.sub low (by rw [addr]; omega) (by rw [addr]; omega)).symm
  have each {p kind} (f : FileRep k p kind) (member : p=stdin ∨ p=stdout ∨ p=stderr ∨ ∃ f ∈ files, f.ptr=p) : FileRep m p kind := by
    by_cases eq : p=selected
    · exact eq ▸ stream (eq ▸ f)
    · apply f.ofFieldsWithFlags view
      · rw [same f eq member 0 32 (by decide) (by decide)]; exact f.flags
      · intro off bits bd; exact same f eq member off bits bd.2.1 bd.2.2
  have tty : m.tty? s.pty=k.tty? s.pty := congrArg (fun ts => ts.get? s.pty) kernel.terminal
  apply Refill.preserveDescriptors inv view (fun {fd t} => kernel.desc fd t)
  · intro p bits hr
    have low : ∀ r ∈ Refill.globalWords, r.1.toNat+r.2/8≤Memory.userLimit := by decide +kernel
    exact load _ _ (low _ hr) (g.globals _ hr)
  · intro p kind f member; exact each f (.inr member)
  · intro f hf off ho
    have rep := (inv.heapFiles f hf).2.2.1
    have limit : off+8≤fileBytes := by rcases List.mem_cons.mp ho with rfl|ho; decide; obtain rfl := List.mem_singleton.mp ho; decide
    have addr := toNat_add_ofNat rep.readable.1 (show off<fileBytes by omega)
    exact load _ 64 (by rw [addr]; have := rep.readable.1; omega) (g.links f hf off ho)
  · intro p hp
    have pendingEq {p kind} (f : FileRep k p kind) (diff : p≠selected) (mem : p=stdout ∨ p=stderr) : pending m p=pending k p := by
      have member : p=stdin ∨ p=stdout ∨ p=stderr ∨ ∃ f∈files, f.ptr=p := by rcases mem with eq|eq; exact .inr (.inl eq); exact .inr (.inr (.inl eq))
      unfold pending; rw [same f diff member 40 64 (by decide) (by decide),same f diff member 56 64 (by decide) (by decide)]
    rcases List.mem_cons.mp hp with rfl|hp
    · exact pendingEq inv.staticOut g.distinct.2.1.symm (.inl rfl)
    · obtain rfl := List.mem_singleton.mp hp; exact pendingEq inv.staticErr g.distinct.2.2.symm (.inr rfl)
  · exact each inv.staticIn (.inl rfl)
  · exact inv.phaseValid
  · rw [tty]; exact inv.queue
  · rw [same inv.staticIn g.distinct.1.symm (.inl rfl) 0 32 (by decide) (by decide)]; exact inv.eofFlag
  · rw [same inv.staticIn g.distinct.1.symm (.inl rfl) 8 64 (by decide) (by decide),
        same inv.staticIn g.distinct.1.symm (.inl rfl) 16 64 (by decide) (by decide)]
    exact inv.eofDrained
  · unfold written; rw [tty]

end ProvableZdr.Llama2c.Musl.Stdio
