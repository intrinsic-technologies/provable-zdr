import ProvableZdr.Llama2c.Musl.Stdio.RefillInv

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The writable output window and scratch slots are physically separate
from global words, stdin, the other output FILE, and every heap FILE. -/
structure OutputRetained (k : KernelData) (p : Ptr) (files : List OpenFileSlot) (ws : List Range) : Prop where
  globals : ∀ r∈Refill.globalWords, ∀ w∈ws, Apart k r.1 (r.2/8) w.1 w.2
  stdin : ∀ w∈ws, Apart k Stdio.stdin fileBytes w.1 w.2
  other : ∀ q∈[stdout,stderr], q≠p → ∀ w∈ws, Apart k q fileBytes w.1 w.2
  heap : ∀ f∈files, ∀ w∈ws, Apart k f.ptr fileBytes w.1 w.2

private theorem sameKind {k p a b} (x : FileRep k p a) (y : FileRep k p b) : a=b := by
  have eq := x.descriptor.symm.trans y.descriptor
  cases a <;> cases b <;> simp_all [FileKind.fd]

/-- A buffered update or writer callback preserves the other FILEs. Its
kernel result supplies the descriptor and queue facts and accounts for both
delivered bytes and the bytes left pending on the selected stream. -/
theorem preserveOutputState {k m p files ws s H phase n} (inv : StdioInv s (FileHeap.owns H) files phase k)
    (view : Memory.space m=Memory.space k)
    (load : ∀ {q : Ptr} {bits : Nat}, q.toNat+bits/8≤Memory.userLimit → (∀ w∈ws, Apart k q (bits/8) w.1 w.2) →
      memLoad m q bits=memLoad k q bits)
    (desc : ∀ {fd target}, DescriptorIs k fd target → DescriptorIs m fd target)
    (queue : ∃ tty, m.tty? s.pty=some tty ∧ tty.canonical=true ∧ tty.remainingInput=phase.queue s.systemLine s.userLine s.tail)
    (g : OutputRetained k p files ws) (which : p=stdout ∨ p=stderr)
    (updated : ∀ {kind}, FileRep k p kind → (kind=.stdout ∨ kind=.stderr) → FileRep m p kind)
    (balance : written s m+pending m p≤written s k+pending k p+n)
    (room : written s k+pending k stdout+pending k stderr+n≤Spec.Llama2c.outMax) :
    StdioInv s (FileHeap.owns H) files phase m := by
  have same {q kind} (f : FileRep k q kind) (away : ∀ w∈ws, Apart k q fileBytes w.1 w.2)
      (off bits : Nat) (lo : 0<bits/8) (hi : off+bits/8≤fileBytes) : field m q off bits=field k q off bits := by
    have low := f.readable.1
    have addr := toNat_add_ofNat low (show off<fileBytes by omega)
    apply load (by rw [addr]; omega)
    intro w hw; exact ((away w hw).symm.sub low (by rw [addr]; omega) (by rw [addr]; omega)).symm
  have transfer {q kind} (f : FileRep k q kind) (away : ∀ w∈ws, Apart k q fileBytes w.1 w.2) : FileRep m q kind := by
    apply f.ofFieldsWithFlags view
    · rw [same f away 0 32 (by decide) (by decide)]; exact f.flags
    · intro off bits h; exact same f away off bits h.2.1 h.2.2
  have static {q kind} (f : FileRep k q kind) (member : q∈[stdout,stderr]) : FileRep m q kind := by
    by_cases sel : q=p
    · subst q
      apply updated f
      rcases which with rfl|rfl
      · exact .inl (sameKind f inv.staticOut)
      · exact .inr (sameKind f inv.staticErr)
    · exact transfer f (g.other q member sel)
  apply Refill.preserveWithBudget inv view desc
  · intro q bits hq
    have low : ∀ r ∈ Refill.globalWords, r.1.toNat+r.2/8≤Memory.userLimit := by decide +kernel
    exact load (low _ hq) (g.globals _ hq)
  · intro q kind f member
    rcases member with rfl|rfl|⟨slot,live,rfl⟩
    · exact static f (by decide)
    · exact static f (by decide)
    · exact transfer f (g.heap slot live)
  · intro f hf off ho
    apply same (inv.heapFiles f hf).2.2.1 (g.heap f hf) off 64 (by decide)
    rcases List.mem_cons.mp ho with rfl|ht; decide; obtain rfl := List.mem_singleton.mp ht; decide
  · exact transfer inv.staticIn g.stdin
  · exact inv.phaseValid
  · exact queue
  · rw [same inv.staticIn g.stdin 0 32 (by decide) (by decide)]; exact inv.eofFlag
  · rw [same inv.staticIn g.stdin 8 64 (by decide) (by decide),same inv.staticIn g.stdin 16 64 (by decide) (by decide)]; exact inv.eofDrained
  · have keep {q kind} (f : FileRep k q kind) (member : q∈[stdout,stderr]) (ne : q≠p) : pending m q=pending k q := by
      unfold pending; rw [same f (g.other q member ne) 40 64 (by decide) (by decide),same f (g.other q member ne) 56 64 (by decide) (by decide)]
    rcases which with rfl|rfl
    · rw [keep inv.staticErr (by decide) (by decide)]; omega
    · rw [keep inv.staticOut (by decide) (by decide)]; omega

/-- A pure buffered output update can increase the number of pending
bytes. Any caller-provided headroom covers precisely that increase. -/
theorem preserveOutput {k m p files ws s H phase n} (inv : StdioInv s (FileHeap.owns H) files phase k)
    (fr : KeptBytes k m ws) (g : OutputRetained k p files ws) (which : p=stdout ∨ p=stderr)
    (updated : ∀ {kind}, FileRep k p kind → (kind=.stdout ∨ kind=.stderr) → FileRep m p kind)
    (delta : pending m p=pending k p+n)
    (room : written s k+pending k stdout+pending k stderr+n≤Spec.Llama2c.outMax) :
    StdioInv s (FileHeap.owns H) files phase m := by
  obtain ⟨back,eq⟩ := fr.eq
  apply preserveOutputState inv fr.space (fun h a => fr.load h a) ?_ ?_ g which updated ?_ room
  · intro fd target h
    obtain ⟨tab,entry,desc,t,slot,found,kind⟩ := h; rw [eq]; exact ⟨tab,entry,desc,t,slot,found,kind⟩
  · rw [eq]; exact inv.queue
  · have unchanged : written s m=written s k := by rw [eq]; rfl
    rw [unchanged,delta]; omega

end ProvableZdr.Llama2c.Musl.Stdio
