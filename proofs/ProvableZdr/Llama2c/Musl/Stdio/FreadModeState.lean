import ProvableZdr.Llama2c.Musl.Stdio.FreadMode
import ProvableZdr.Llama2c.Musl.Stdio.ToreadState

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

theorem ModeResult.stream {c m o kind} (h : ModeResult c m o) (room : ModeRoom c m) (rep : FileRep m (fp c) kind) :
    let limit := kind.buffer (fp c) + BitVec.ofNat 64 kind.capacity
    FileRep o.store (fp c) kind ∧ field o.store (fp c) 0 32=field m (fp c) 0 32 ∧
      field o.store (fp c) 8 64=limit ∧ field o.store (fp c) 16 64=limit := by
  obtain ⟨inner,mem,_,ptr,g,post⟩ := h.call
  have push : KeptBytes m inner.mem [(childSlot c,8)] := mem ▸ KeptBytes.store _ _ _
  have fields (off bits : Nat) (lo : 0<bits/8) (hi : off+bits/8≤232) :
      field inner.mem (fp c) off bits=field m (fp c) off bits := by
    apply push.load (room.file.readAt off _ hi lo).1
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact (room.file.apartFrame room.linkFile off _ hi lo).symm
  have f : FileRep inner.mem (fp c) kind := by
    apply rep.ofFieldsWithFlags push.space
    · rw [fields 0 32 (by decide) (by decide)]; exact rep.flags
    · intro off bits bound; exact fields off bits bound.2.1 bound.2.2
  have store := post.2.1
  change o.store=Toread.resetInput (Toread.clearOutput (Toread.setMode inner (word inner.args 7)) (word inner.args 7)) (word inner.args 7) at store
  rw [ptr] at store; rw [store]
  obtain ⟨file,flags,start,last⟩ := Toread.streamState g f
  exact ⟨file,flags.trans (fields 0 32 (by decide) (by decide)),start,last⟩

/-- From the tested return of __toread, dispatch a live FILE or return
zero items immediately when its EOF flag was already set. -/
theorem modeBranch {c v m n} (l : Loop c v n) (s : List (Frame KernelData)) (flags : BitVec 32)
    (rc : word v 0=Toread.eofResult flags) :
    ∃ w, (block 12 Fn.fread.b12 v m s).blockStep image =
      .next (if flags &&& 16=0 then block 13 Fn.fread.b13 w m s else block 15 Fn.fread.b15 w m s) ∧ Loop c w n := by
  rw [Toread.eofBit] at rc
  by_cases good : flags &&& 16=0
  all_goals
    simp only [good, ↓reduceIte] at rc ⊢
    change Value.get 64 v[0]=_ at rc
    rw [Thread.blockStep_enter lookup,Fn.fread.b12_eval,rc]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fread.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨l.file,l.sp,l.dest,l.remaining,l.items,l.width,l.total,l.df,l.ctrl⟩⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fread
