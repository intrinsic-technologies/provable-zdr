import ProvableZdr.Llama2c.ChatLoop.Output.FirstPrefix

namespace ProvableZdr.Llama2c.ChatLoop.Output.FirstProbe
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio StdoutWrite Composition
open Spec.Llama2c (pipeBytes)

/-- Disjointness of the two Musl.Stdio.stdin cursors and the unread buffer from a
    callback's writes, measured before that callback. -/
structure UnreadApart (m : KernelData) (ranges : List Range) : Prop where
  cursors : ∀ off, off=8 ∨ off=16 → ∀ w ∈ ranges, Apart m (stdin+BitVec.ofNat 64 off) 8 w.1 w.2
  buffer : ∀ i, (field m stdin 8 64).toNat+i < (field m stdin 16 64).toNat →
    ∀ w ∈ ranges, Apart m (field m stdin 8 64+BitVec.ofNat 64 i) 1 w.1 w.2

/-- The probe leaves the Musl.Stdio.stdin suffix and both output charges equal at entry
    to its nested writer. Only the four output cursor words need separation. -/
theorem Prefix.windows {c inner : Call} {l : Launch} {remaining} (prefix_ : Prefix c inner)
    (input : PipeInputWindow l {l.initial with external:=c.mem} remaining)
    (unread : UnreadApart c.mem (writes c))
    (meter : ∀ p ∈ [stdout,stderr], ∀ off ∈ [40,56], ∀ w ∈ writes c,
      Apart c.mem (p+BitVec.ofNat 64 off) 8 w.1 w.2) :
    PipeInputWindow l {l.initial with external:=inner.mem} remaining ∧
      Loop.pipeSpent l inner.mem=Loop.pipeSpent l c.mem := by
  obtain ⟨xs,bytes,queue⟩ := input
  have pipes (id : PipeId) : pipeBytes {l.initial with external:=inner.mem} id =
      pipeBytes {l.initial with external:=c.mem} id := by
    simp only [pipeBytes, KernelData.pipe?,prefix_.pipes]
  have cell (off : Nat) (which : off=8 ∨ off=16) :
      field inner.mem stdin off 64=field c.mem stdin off 64 :=
    prefix_.load _ _ (by rcases which with rfl|rfl <;> decide) (unread.cursors off which)
  have pos := cell 8 (.inl rfl)
  have extent : (field c.mem stdin 16 64).toNat=(field c.mem stdin 8 64).toNat+xs.length := bytes.extent
  constructor
  · refine ⟨xs,⟨?_,?_,?_⟩,(pipes _ ▸ queue)⟩
    · change (field inner.mem stdin 16 64).toNat=(field inner.mem stdin 8 64).toNat+xs.length
      rw [cell 16 (.inr rfl),pos,extent]
    · intro nonempty
      change Readable inner.mem (field inner.mem stdin 8 64) xs.length
      rw [pos]; exact Exit.readableOfSpace prefix_.space (bytes.readable nonempty)
    · intro i hi
      change memLoad inner.mem (field inner.mem stdin 8 64+BitVec.ofNat 64 i) 8=_
      rw [pos]
      have rd : Readable c.mem (field c.mem stdin 8 64) xs.length := bytes.readable (by intro nil; simp [nil] at hi)
      have addr := toNat_add_ofNat rd.1 hi
      exact (prefix_.load _ 8 (by rw [addr]; have := rd.1; omega) (unread.buffer i (by rw [extent]; omega))).trans (bytes.bytes i hi)
  · have stream (p : Ptr) (member : p ∈ [stdout,stderr]) :
        Musl.Stdio.pending inner.mem p=Musl.Stdio.pending c.mem p := by
      have atOff (off : Nat) (h : off ∈ [40,56]) : field inner.mem p off 64=field c.mem p off 64 := by
        apply prefix_.load _ _ _ (meter p member off h)
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member h
        rcases member with rfl|rfl <;> rcases h with rfl|rfl <;> decide
      unfold Musl.Stdio.pending
      rw [atOff 40 (by decide),atOff 56 (by decide)]
    change (pipeBytes {l.initial with external:=inner.mem} _).length + Musl.Stdio.pending inner.mem stdout + Musl.Stdio.pending inner.mem stderr =
      (pipeBytes {l.initial with external:=c.mem} _).length + Musl.Stdio.pending c.mem stdout + Musl.Stdio.pending c.mem stderr
    rw [pipes,stream stdout (by decide),stream stderr (by decide)]

/-- The first stdout callback returns with the original Musl.Stdio.stdin suffix. Its
    charge is bounded by the fresh count supplied by the physical caller. -/
theorem accounted {a o rs remaining} (ready : Room a) (post : spec.post a o rs)
    (input : PipeInputWindow a.launch {a.launch.initial with external:=a.caller.mem} remaining)
    (target : word a.caller.args 7=stdout) (unread : UnreadApart a.caller.mem (writes a.caller))
    (meter : ∀ p ∈ [stdout,stderr], ∀ off ∈ [40,56], ∀ w ∈ writes a.caller,
      Apart a.caller.mem (p+BitVec.ofNat 64 off) 8 w.1 w.2)
    (layout : ∀ before m inner, Probed a before m → Child a.caller Syscalls.Errno.ENOTTY.result m inner →
      FileRep inner.mem (WriteRequest.file inner) .stdout ∧ UnreadApart inner.mem (WriteRequest.preciseWrites inner) ∧
      ∀ off, off=40 ∨ off=56 → ∀ w ∈ WriteRequest.preciseWrites inner, Apart inner.mem (stderr+BitVec.ofNat 64 off) 8 w.1 w.2) :
    PipeInputWindow a.launch {a.launch.initial with external:=o.store} remaining ∧
      Loop.pipeSpent a.launch o.store ≤ Loop.pipeSpent a.launch a.caller.mem + (word a.caller.args 2).toNat := by
  obtain ⟨_,_,before,m,inner,mid,tail,_,_,_,probed,child,called,_,last,_⟩ := post
  obtain ⟨atWriter,charged⟩ := (probed.prefix child).windows input unread meter
  obtain ⟨entry,_⟩ := ready.child before m probed inner child
  obtain ⟨rep,cells,other⟩ := layout before m inner probed child
  obtain ⟨writeBefore,answers,raw,k,resumed,v,native,_,wrote,_,_,elapsed,_⟩ := called
  have read := writerInputWindow wrote entry.scratch atWriter cells.cursors cells.buffer
  refine ⟨Guide.windowAfterTimers last (Guide.windowAfterTimers elapsed read),?_⟩
  have bound := stdoutWriterCost wrote entry.scratch (child.file.trans target) rep entry.input.access other
  rw [Guide.spentAfterTimers _ last, Guide.spentAfterTimers _ elapsed]
  change Loop.pipeSpent a.launch native.store ≤ Loop.pipeSpent a.launch inner.mem + (word inner.args 2).toNat at bound
  rwa [charged,child.count] at bound

end ProvableZdr.Llama2c.ChatLoop.Output.FirstProbe
