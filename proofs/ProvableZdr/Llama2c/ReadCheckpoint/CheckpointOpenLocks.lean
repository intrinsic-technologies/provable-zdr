import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileOrigin

namespace ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Composition Mallocng

structure ListWords (k : KernelData) : Prop where
  need : Readable k ListAdd.need 1 ∧ memLoad k ListAdd.need 8 = 0
  lock : Readable k ListAdd.lock 4 ∧ memLoad k ListAdd.lock 32 = 0
  head : Readable k ListAdd.head 8 ∧ Writable code k ListAdd.head 8

theorem ListWords.timers {a b} (h : ListWords a) (time : TimersExpired a b) : ListWords b := by
  have view := congrArg (·.getD {}) time.memory.1
  have load := Musl.memLoad_of_memory time.memory.1 time.memory.2.1
  exact ⟨⟨Musl.Stdio.Exit.readableOfSpace view h.need.1,(load _ _).trans h.need.2⟩,
    ⟨Musl.Stdio.Exit.readableOfSpace view h.lock.1,(load _ _).trans h.lock.2⟩,
    ⟨Musl.Stdio.Exit.readableOfSpace view h.head.1,Musl.Stdio.Exit.writableOfSpace view h.head.2⟩⟩

private theorem insertedWords {c : Call} {p old k m} (insert : Fdopen.Inserted c p old k m)
    (geo : Fdopen.ListRoom c p old k) : ListWords m := by
  obtain ⟨child,arg,sp,mem,rfl⟩ := insert
  have room := geo.child arg sp mem
  let frame := ListAdd.frame child old (ListAdd.finishSpills child old) child.mem
  have endNeed := frame.load (n:=8) (a:=ListAdd.need) room.needLocks.1.1 (fun x hx => by
    obtain ⟨a,member,rfl⟩ := List.mem_map.mp hx
    exact room.needApart _ (ListAdd.valid child old a member).1)
  have endLock := frame.load (n:=32) (a:=ListAdd.lock) room.lockWord.1.1 (fun x hx => by
    obtain ⟨a,member,rfl⟩ := List.mem_map.mp hx
    exact room.lockApart _ (ListAdd.valid child old a member).1)
  have good : ListAdd.Cell.Valid old .head := by simp [ListAdd.Cell.Valid]
  exact ⟨⟨frame.readable room.needLocks.1,endNeed.trans room.needLocks.2⟩,
    ⟨frame.readable room.lockWord.1,endLock.trans room.lockWord.2⟩,
    ⟨frame.readable (room.read .head good),frame.writable (room.write .head good (by decide))⟩⟩

/-- Fopen's admitted list insertion reads the two zero lock words. Reuse
    that same native room at the actual allocation and after the final RET. -/
theorem FileMalloc.openLocks {l} (p : FileMalloc l) {n o r} (opened : p.openResult n o r)
    (nz : word o.values 0 ≠ 0) : ListWords o.store := by
  obtain ⟨owned,allocs,_,k,ws,frame,pieces,insert⟩ := opened.finished nz
  have same := opened.initialized.1
  have nonzero : word p.mid.values 0 ≠ 0 := by rw [same,←opened.same]; exact nz
  obtain bad|fresh := p.answer
  · exact (nonzero bad.1).elim
  have alloc := p.allocation
  have footer := Fdopen.footerAfterMalloc p.ready.entry (a:=(p.a.wrap p.inner).heap p.args)
    rfl p.ready.start alloc.heap p.ready.foreign p.ready.kept
  have storage := (FileHeap.Storage.ofNewAlloc (c:=(p.a.wrap p.inner).heap p.args) p.heap p.ready.codeEq fresh).1
  have geom := p.ready.room p.args p.live p.mid p.J alloc.heap _ same (same ▸ storage) owned allocs footer
  have advanced := geom.advance (d:=⟨p.mid.values,k⟩) frame rfl pieces
  exact (insertedWords insert advanced.list).timers (opened.times nz)

theorem FileOrigin.magicLocks {l} {p : FileMalloc l} {pages} (origin : FileOrigin p pages)
    {n o r first} (opened : p.openResult n o r) (nz : word o.values 0 ≠ 0) (first_ : First o first) :
    ListWords first.mem := by
  have h := p.openLocks opened nz
  have geometry := origin.openFrame opened nz
  obtain ⟨w,test,args,mem⟩ := first_
  have frame : KeptBytes o.store first.mem [(slot w,8)] := mem ▸ KeptBytes.store ..
  have sp : slot w = slot o.values := congrArg (fun v : Value => v.get 64-8) (test.get 4 (by decide) (by decide))
  have floor := geometry.layout.stackBase
  have hi := geometry.locals.1
  have fixed {addr : Ptr} {bits : Nat} (rd : Readable o.store addr (bits/8)) (bound : addr.toNat+bits/8 ≤ 0x419000) :
      memLoad first.mem addr bits = memLoad o.store addr bits := by
    apply frame.load rd.1
    intro range member; obtain rfl := List.mem_singleton.mp member
    apply geometry.window.injective.apart rd.1 (by change (slot w).toNat+8 ≤ Memory.userLimit; rw [sp]; omega)
    left; change addr.toNat+bits/8 ≤ (slot w).toNat; rw [sp]; omega
  exact ⟨⟨frame.readable h.need.1,(fixed (bits:=8) h.need.1 (by decide)).trans h.need.2⟩,
    ⟨frame.readable h.lock.1,(fixed (bits:=32) h.lock.1 (by decide)).trans h.lock.2⟩,
    ⟨frame.readable h.head.1,frame.writable h.head.2⟩⟩

end ProvableZdr.Llama2c.ReadCheckpoint.FileReader
