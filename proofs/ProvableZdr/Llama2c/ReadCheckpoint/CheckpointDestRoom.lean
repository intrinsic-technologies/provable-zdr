import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointRefillHistory
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderDestination
import ProvableZdr.Llama2c.Musl.Stdio.FreadTimerContents

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng ReadRequest

theorem RefillState.timerDestRoom {c above initial inode pages body}
    (start : RefillState c above initial inode pages body c.mem true) (h : HeaderRoom c above)
    (whole : Writable code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes)) : Fread.Timer.DestRoom c := by
  refine ⟨h.destWrite.1,?_,?_⟩
  · intro n m log past r hr
    obtain ⟨bound,here⟩ := start.timerHistory h whole en below statics past
    exact h.destBeforeMode bound here.view hr
  intro n m log past o mode v loop a child ready r hr
  obtain ⟨bound,here⟩ := start.timerHistory h whole en below statics past
  have lt : n.toNat<(Fread.size c).toNat := by
    apply Nat.lt_of_le_of_ne bound; intro eq
    have same := BitVec.eq_of_toNat_eq eq
    apply ready.input.positive
    rw [child.count,same,BitVec.sub_self]; rfl
  have live := here.oriented h mode child
  have win := h.window.of_space live.view
  have buf : a.buf=checkpointBuf c := by
    have e := ready.input.buffer
    rw [child.file,live.file.buf] at e; exact e.symm
  have err := (callbackPreparedTls (buf:=checkpointBuf c) child win ((callbackFS loop child) ▸ live.tls)).1.errnoOut
  have dl := h.destLow
  have dh := h.destHigh
  have upper := win.high
  have floor := win.low
  have byteLim := h.destWrite.1
  have fileLim : (Fread.fp c).toNat+1264≤Memory.userLimit := h.allocated.1
  have gap := h.offStack
  change (Fread.fp c).toNat+1264≤(c.rsp-BitVec.ofNat 64 2208).toNat ∨
    (c.rsp-BitVec.ofNat 64 2208).toNat+(2208+above)≤(Fread.fp c).toNat at gap
  rw [win.base] at gap
  apply win.injective.apart (by omega)
  all_goals rcases callbackFootprintFrom h child lt r (buf ▸ hr) with stack|dest|file|rfl
  all_goals first | change (Fread.dst c).toNat+n.toNat≤_ ∨ _≤(Fread.dst c).toNat | skip
  all_goals first | change (Fread.fp c).toNat≤r.1.toNat ∧ r.1.toNat+r.2≤(Fread.fp c).toNat+1264 at file | skip
  all_goals first | omega | (have := err.1; have := err.2; dsimp only [Prod.fst,Prod.snd]; omega)

end ProvableZdr.Llama2c.ReadCheckpoint
