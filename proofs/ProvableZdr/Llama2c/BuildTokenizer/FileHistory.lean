import ProvableZdr.Llama2c.BuildTokenizer.FileMode
import ProvableZdr.Llama2c.Musl.Stdio.ExitFileWindows

namespace ProvableZdr.Llama2c.BuildTokenizer.File
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng

/-- Separation of the destination, unread FILE bytes, TLS and stack for
    this invocation. Its callbacks are the ones in the actual fread history. -/
structure ReadRoom (c : Call) (left : Nat) : Prop extends Fread.DestRoom c where
  retained : Fread.Retained c [⟨Fread.fp c,.tokenizer⟩]
  buffered : ∀ w∈Fread.regions c Fread.bufferWrites, Apart c.mem (Fread.first c) left w.1 w.2
  prefixWrite : ∀ w∈Fread.regions c Fread.bufferWrites, Writable Img.code c.mem w.1 w.2
  refills : ∀ {n m prior a o log}, Fread.History c n m prior → Fread.RefillStep c n m a o log →
    (∀ w∈ReadFile.footprint a.caller a.buf, Writable Img.code a.caller.mem w.1 w.2) ∧
    ReadFile.ScratchApart a.caller a.buf ∧ Apart a.caller.mem a.buf 1024 (ReadReply.lastByte a.caller) 1

structure Progress (c : Call) (m : KernelData) (count : Ptr) (id : FileId) (pos : Nat)
    (pages : ReadFileVector.Pages) (bytes : List UInt8) (initial : KernelState) : Prop
    extends Llama2c.ReadCheckpoint.RefillKernel m id pages bytes initial where
  file : FileRep m (Fread.fp c) .tokenizer
  bound : count.toNat≤(Fread.size c).toNat
  cursor : ∃ left, Cursor m (Fread.fp c) id bytes (pos+count.toNat) left ∧ (count.toNat<(Fread.size c).toNat → left=0)
  destination : ∀ i<count.toNat, memLoad m (Fread.dst c+BitVec.ofNat 64 i) 8=(bytes.getD (pos+i) 0).toBitVec

private theorem start {c k id pos left pages bytes initial} (r : ReadRoom c left) (en : Fread.Entry c)
    (src : Llama2c.ReadCheckpoint.RefillKernel c.mem id pages bytes initial) (f : FileRep c.mem (Fread.fp c) .tokenizer)
    (at_ : Cursor c.mem (Fread.fp c) id bytes pos left) (copy : Fread.Buffered c k) :
    Progress c k (Fread.takeCount c) id pos pages bytes initial := by
  obtain ⟨cnt,next,dst⟩ := at_.buffered copy r.buffered
  have member : Fread.represented [⟨Fread.fp c,.tokenizer⟩] (Fread.fp c) := .inr (.inr (.inr ⟨_,List.mem_cons_self,rfl⟩))
  exact ⟨src.kept copy.frame r.prefixWrite,copy.anyStream en r.retained f member,cnt ▸ Nat.min_le_right ..,
    ⟨_,next,by intro h; omega⟩,dst⟩

private theorem refill {c m n id pos left pages bytes initial a o prior log}
    (r : ReadRoom c left) (ready : Fread.RegularReady c)
    (past : Fread.History c n m prior) (step : Fread.RefillStep c n m a o log)
    (h : Progress c m n id pos pages bytes initial) :
    Progress c o.store (n+word o.values 0) id pos pages bytes initial := by
  obtain ⟨oriented,mode,v,loop,child⟩ := step.oriented
  have upper := h.bound
  have remaining : (word a.caller.args 2).toNat=(Fread.size c).toNat-n.toNat :=
    child.count ▸ BitVec.toNat_sub_of_le (BitVec.le_def.mpr upper)
  have positive := step.ready.input.positive
  have nz : (word a.caller.args 2).toNat≠0 := by bv_omega
  have more : n.toNat<(Fread.size c).toNat := by omega
  obtain ⟨avail,curs,e⟩ := h.cursor
  obtain rfl := e more
  have at_ := callbackEntry h.toRefillKernel h.file (by simpa using curs.kernel) (ready.iteration n m prior past more).room mode child
  have fd := step.ready.input.descriptor.symm.trans at_.rep.descriptor
  have ⟨writes,scratch,apart⟩ := r.refills past step
  obtain ⟨fetched,t⟩ := at_.offset.read fd step.ready step.result at_.image (by simpa using curs.limit) at_.sys.files
    (fun w hw => writes w (List.mem_append_left _ (List.mem_append_left _ hw))) scratch apart
  have cur := t.cursor step.ready at_.empty at_.low
  have got := t.delivered
  have le : (word o.values 0).toNat≤(word a.caller.args 2).toNat := got ▸ Nat.min_le_right ..
  have noWrap : (n+word o.values 0).toNat=n.toNat+(word o.values 0).toNat := by
    have cap := (Fread.size c).isLt; apply BitVec.toNat_add_of_lt; omega
  have offset : pos+(n+word o.values 0).toNat=(pos+n.toNat)+(word o.values 0).toNat := by rw [noWrap]; omega
  have sys := at_.toRefillKernel.afterRead step.result step.ready writes
  have file := step.result.stream step.ready at_.rep (.inr rfl) scratch
  rw [child.file] at cur file
  refine ⟨sys,file,by rw [noWrap]; omega,⟨fetched-(word o.values 0).toNat,by rw [offset]; exact cur,?_⟩,?_⟩
  · rw [noWrap]; intro less; omega
  · intro i hi
    rw [noWrap] at hi
    by_cases prev : i<n.toNat
    · exact (step.earlier past r.toDestRoom upper prev).trans (h.destination i prev)
    · have j : n.toNat+(i-n.toNat)=i := by omega
      have add := congrArg (BitVec.ofNat 64) j
      rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at add
      have b := t.destination (i-n.toNat) (by omega)
      rw [child.dest,BitVec.add_assoc,add,show pos+n.toNat+(i-n.toNat)=pos+i by omega] at b
      exact b

/-- Every accepted prefix obtains its bytes at the logical cursor, even when
    the kernel delivers a succession of positive short readv replies. -/
theorem history {c m n id pos left pages bytes initial log}
    (r : ReadRoom c left) (ready : Fread.RegularReady c) (src : Llama2c.ReadCheckpoint.RefillKernel c.mem id pages bytes initial)
    (file : FileRep c.mem (Fread.fp c) .tokenizer) (at_ : Cursor c.mem (Fread.fp c) id bytes pos left)
    (past : Fread.History c n m log) : Progress c m n id pos pages bytes initial := by
  induction past with
  | start b => exact start r ready.entry src file at_ b
  | next h step _ ih => exact refill r ready h step ih

/-- A full one-item fread gives every byte at the requested logical offset.
    A short item leaves both the read and write windows empty for exit(1). -/
theorem result {c o log id pos left pages bytes initial}
    (r : ReadRoom c left) (ready : Fread.RegularReady c) (src : Llama2c.ReadCheckpoint.RefillKernel c.mem id pages bytes initial)
    (file : FileRep c.mem (Fread.fp c) .tokenizer) (at_ : Cursor c.mem (Fread.fp c) id bytes pos left)
    (post : Fread.regularSpec.post c o log) :
    (word o.values 0=1 → Progress c o.store (Fread.size c) id pos pages bytes initial) ∧
    (word o.values 0=0 → ExitFile.consumed o.store (Fread.fp c) ∧ ExitFile.drained o.store (Fread.fp c)) := by
  obtain ⟨_,res,_⟩ := post
  cases res with
  | full past count => exact ⟨fun _ => history r ready src file at_ past,by rw [count]; intro impossible; contradiction⟩
  | sticky past lt stopped count =>
    obtain ⟨u,mode,_,store⟩ := stopped
    have h := history r ready src file at_ past
    have state := mode.stream (ready.iteration _ _ _ past lt).room h.file
    exact ⟨by rw [count]; intro impossible; contradiction,fun _ => store ▸ ⟨state.2.2.1.trans state.2.2.2.symm,state.1.noPendingWrite (by decide) (by decide)⟩⟩
  | stopped past lt step zero store count =>
    have h := refill r ready past step (history r ready src file at_ past)
    obtain ⟨available,cur,done_⟩ := h.cursor
    have z := done_ (by rw [zero]; bv_omega)
    have eq := cur.range
    rw [z,Nat.add_zero] at eq
    exact ⟨by rw [count]; intro impossible; contradiction,fun _ => store ▸ ⟨BitVec.eq_of_toNat_eq eq.symm,h.file.noPendingWrite (by decide) (by decide)⟩⟩

end ProvableZdr.Llama2c.BuildTokenizer.File
