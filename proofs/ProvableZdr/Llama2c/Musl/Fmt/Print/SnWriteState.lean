import ProvableZdr.Llama2c.Musl.Fmt.Print.SnWriteWindow
import ProvableZdr.Llama2c.Musl.Fmt.Print.WriterBytes

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

/-- Committed destination bytes after zero, one or two spans. The cursor
and capacity refer to those same bytes in the actual machine cookie. -/
structure SnState (c : Call) (S co d : BitVec 64) (q space : Nat) (bytes : List UInt8) (m : KernelData) : Prop where
  frame : KeptBytes c.mem m (snWrites c S co d q)
  saved : SnSlots c S m
  fit : bytes.length≤q+snCount c
  dest : memLoad m co 64=d+u64 bytes.length
  room : memLoad m (co+8#64) 64=u64 (space-bytes.length)
  data : chunk m d bytes.length=bytes

theorem SnInput.startState {c S co b d q space m} (h : SnInput c S co b d q space)
    (slots : SnSlots c S m) (saved : KeptBytes c.mem m [(S,48)]) : SnState c S co d q space [] m := by
  have coAway : Apart c.mem co 16 S 48 :=
    h.stackCookie.symm.sub h.stack.low (Nat.le_refl _) (by omega)
  have load (a : Nat) (bound : a+8≤16) : memLoad m (co+u64 a) 64=memLoad c.mem (co+u64 a) 64 := by
    apply saved.load (h.area.readAt a 8 bound (by decide)).1
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact (h.area.apartOut coAway.symm a 8 bound (by decide)).symm
  have stackLow := h.stack.low
  refine ⟨(KeptBytes.refl c.mem _).extend saved (a:=S) (n:=48) (by simp [snWrites]) (Nat.le_refl _) (Nat.le_refl _)
    (by omega),slots,Nat.zero_le _,?_,?_,rfl⟩
  · have x := load 0 (by decide); simpa [u64,h.cursor] using x
  · exact (load 8 (by decide)).trans (by simpa using h.room)

/-- A memcpy touches its link and a destination slice. Both cookie
words keep the values needed for the following pointer update. -/
theorem SnInput.cookieKept {c S co b d q space m k len} (h : SnInput c S co b d q space)
    (view : Memory.space m=Memory.space c.mem) (i : Nat) (fit : i+len≤q+snCount c)
    (changed : KeptBytes m k [(S,8),(d+u64 i,len)]) :
    memLoad k co 64=memLoad m co 64 ∧ memLoad k (co+8#64) 64=memLoad m (co+8#64) 64 := by
  have pos := toNat_add_ofNat h.output.low (by unfold snCapacity; omega : i<snCapacity c q)
  have low := h.output.low
  have load (a : Nat) (bound : a+8≤16) : memLoad k (co+u64 a) 64=memLoad m (co+u64 a) 64 := by
    apply changed.load (h.area.readAt a 8 bound (by decide)).1
    intro w hw
    apply Apart.of_space' view
    have far : Apart c.mem co 16 w.1 w.2 := by
      rcases List.mem_cons.mp hw with rfl|one
      · exact h.stackCookie.symm.sub h.stack.low (Nat.le_refl _) (by change S.toNat+8≤S.toNat+56; omega)
      · obtain rfl := List.mem_singleton.mp one
        apply h.cookieDst.sub low
        · change d.toNat≤(d+u64 i).toNat; rw [pos]; omega
        · change (d+u64 i).toNat+len≤d.toNat+snCapacity c q; rw [pos]; unfold snCapacity; omega
    exact (h.area.apartOut far.symm a 8 bound (by decide)).symm
  exact ⟨by simpa [u64] using load 0 (by decide),load 8 (by decide)⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
