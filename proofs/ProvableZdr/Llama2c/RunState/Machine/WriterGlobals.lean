import ProvableZdr.Llama2c.RunState.Machine.WriterFrame

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Musl.Stdio Llama2c.Calls Mallocng Llama2c.Main

private theorem staticFieldWithin {p : Ptr} (low : p.toNat+233≤Memory.userLimit)
    {off bits : Nat} (bound : off+bits/8≤Musl.Stdio.fileBytes) :
    Within (p+BitVec.ofNat 64 off,bits/8) (p,Musl.Stdio.fileBytes) := by
  have at_ := toNat_add_ofNat low (show off<233 by change off+bits/8≤232 at bound; omega)
  unfold Within; dsimp only; rw [at_];omega

theorem MessageStore.otherField {c m} (frame : MessageStore c m) {p : Ptr}
    (which : p=stdin ∨ p=stdout) (off bits : Nat) (bound : off+bits/8≤Musl.Stdio.fileBytes) :
    field m p off bits=field c.mem p off bits := by
  have sub := staticFieldWithin (p:=p) (by rcases which with rfl|rfl <;> decide) bound
  have small : p.toNat+Musl.Stdio.fileBytes≤0x419000 := by rcases which with rfl|rfl <;> decide
  apply frame.load _ _ (Nat.le_trans sub.2 small)
  · apply Mallocng.NumDisjoint.within sub ⟨Nat.le_refl _,Nat.le_refl _⟩
    rcases which with rfl|rfl <;> exact .inr (by decide)
  · apply Mallocng.NumDisjoint.within sub ⟨Nat.le_refl _,Nat.le_refl _⟩
    rcases which with rfl|rfl <;> exact .inl (by decide)

/-- The two-instruction caller can push the return address for exit without
    changing a static FILE word, errno, or the globals used during shutdown. -/
theorem MessageStore.afterLink {c m} (frame : MessageStore c m) (a pc : BitVec 64)
    (high : 0x419000≤a.toNat) (wr : Writable code m a 8) (inj : AllInjective m) :
    MessageStore c (memStore m a pc) := by
  let edit := KeptBytes.store m a pc
  have static (p : Ptr) (bits : Nat) (small : p.toNat+bits/8≤0x419000) :
      memLoad (memStore m a pc) p bits=memLoad m p bits := by
    apply edit.load_disj inj (Nat.le_trans small (by decide))
    intro r member; obtain rfl := List.mem_singleton.mp member
    exact ⟨wr.1,.inl (Nat.le_trans small high)⟩
  have fields (off bits : Nat) (bound : off+bits/8≤Musl.Stdio.fileBytes) :
      field (memStore m a pc) stderr off bits=field m stderr off bits :=
    static _ _ (Nat.le_trans (staticFieldWithin (p:=stderr) (by decide) bound).2 (by decide))
  refine ⟨edit.space.trans frame.space,fun p bits small f e => (static p bits small).trans (frame.load p bits small f e),
    frame.file.ofFields edit.space fields,?_⟩
  simpa only [pending,fields 40 64 (by decide),fields 56 64 (by decide)] using frame.drained

theorem MessageStore.afterTimers {c m k} (frame : MessageStore c m) (history : TimersExpired m k) :
    MessageStore c k := by
  have view := congrArg (·.getD {}) history.memory.1
  have load := Musl.memLoad_of_memory history.memory.1 history.memory.2.1
  have fields (off bits : Nat) : field k stderr off bits=field m stderr off bits := load _ _
  exact ⟨view.trans frame.space,fun p bits small f e => (load p bits).trans (frame.load p bits small f e),
    frame.file.ofFields view (fun i n _ => fields i n),by simpa only [pending,fields] using frame.drained⟩

theorem MessageStore.shutdown {c m l s J} (frame : MessageStore c m) (input : MessageInput l s J c) :
    (Readable m 0x418078 8 ∧ memLoad m 0x418078 64=0x418078) ∧
    ExitReads m ∧ memLoad m 0x4180a8 32=BitVec.ofNat 32 l.tid.val := by
  have read {a n} (rd : Readable c.mem a n) : Readable m a n := ⟨rd.1,Accessible.of_space' frame.space rd.2⟩
  refine ⟨⟨read input.errno.1,(frame.load 0x418078 64 (by decide) (.inr (by decide)) (.inl (by decide))).trans input.errno.2.1⟩,
    ⟨⟨read input.reads.fini.1,?_⟩,⟨read input.reads.weak.1,?_⟩,⟨read input.reads.lock.1,?_⟩,
      read input.reads.tid,read input.reads.flag⟩,?_⟩
  · exact (frame.load 0x416fa8 64 (by decide) (.inl (by decide)) (.inl (by decide))).trans input.reads.fini.2
  · exact (frame.load 0x416fe0 64 (by decide) (.inl (by decide)) (.inl (by decide))).trans input.reads.weak.2
  · exact (frame.load 0x417328 32 (by decide) (.inr (by decide)) (.inl (by decide))).trans input.reads.lock.2
  · exact (frame.load 0x4180a8 32 (by decide) (.inr (by decide)) (.inl (by decide))).trans input.tid

/-- At the fwrite RET the stack pointer is eight bytes above its call slot.
    All 2,216 bytes below the restored pointer are writable in the main frame. -/
theorem messageCallerStack {l row H session v m J g w args} (cut : CutState l .state row H)
    (entry : Entry (callerAt l (atPrefix l row) H session))
    (site : Constructor.At (callerAt l (atPrefix l row) H session) 17 v m J g)
    (stack : word w 4=word v 4) (msg : Diagnostic.Message w (Guard.finalStore v m) args) :
    let c : Call := ⟨args,Diagnostic.pushed w (Guard.finalStore v m) 0x4017af⟩
    Window c.mem (c.rsp+8) 2216 1136 ∧ 0x419000≤(c.rsp+8).toNat-2216 := by
  intro c
  let s := atPrefix l row
  let base := reg s .rsp+8
  have slot : StateSlot l row H s := cut.extra
  have memory := site.finalMemory entry
  have full := returnWindow cut memory (fieldBytes entry memory)
  have sp0 : (callAt s).rsp=reg s .rsp := (entryArgs cut.saved).1
  have sp : c.rsp+8=base+968-1096 := by
    change word args 4+8=_
    rw [msg.sp,stack,site.sp]
    change (callAt s).rsp-120-8+8=_
    dsimp only [base]; rw [sp0];bv_omega
  have edit := KeptBytes.store (Guard.finalStore v m) (word w 4-8) (0x4017af : BitVec 64)
  rw [sp]
  have height : (base+968-1096).toNat=(base+968).toNat-1096 := full.window.at_ (k:=1096) (by decide)
  have bottom : 0x419000≤(base+968).toNat-32712 := slot.layout.stackBase
  exact ⟨((full.window.lower (d:=1096) (by decide)).shrink (by decide) (by decide)).of_space edit.space,
    by rw [height,Nat.sub_sub]; exact Nat.le_trans bottom (Nat.sub_le_sub_left (by decide) _)⟩

end ProvableZdr.Llama2c.RunState.Machine
