import ProvableZdr.Llama2c.BuildTokenizer.BuildNullEntry
import ProvableZdr.Llama2c.ReadCheckpoint.CallbackFrame

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng
open Llama2c.ReadCheckpoint (FreadFileRoom regularBuf callbackPositions callbackSlot)

/-- The first byte of a readable FILE cannot lie anywhere on the unmapped
    zero page. This also separates short null iovecs from the whole FILE. -/
theorem nullPageBelowFile {c above kind} (h : FreadFileRoom c above kind)
    (hole : (Memory.space c.mem).mappingAt? 0=none) : 4096≤(Fread.fp c).toNat := by
  by_cases ok : 4096≤(Fread.fp c).toNat
  · exact ok
  have low : (Fread.fp c).toNat<4096 := by omega
  obtain ⟨mp,found,_⟩ := h.allocated.2 0 (by decide)
  change (Memory.space c.mem).mapping? (((Fread.fp c).toNat+0)/4096)=some mp at found
  change (Memory.space c.mem).mapping? 0=none at hole
  rw [show ((Fread.fp c).toNat+0)/4096=0 by omega,hole] at found
  contradiction

theorem nullCallbackLayout {c d v m above kind} (h : FreadFileRoom c above kind)
    (child : Fread.DataChild c 0 v m d) (view : Memory.space d.mem=Memory.space c.mem)
    (pos : 0<(Fread.size c).toNat) (small : (Fread.size c).toNat≤28)
    (null : Fread.dst c=0) (hole : (Memory.space c.mem).mappingAt? 0=none) :
    NullCallback.Layout d (regularBuf c) := by
  have win := h.window.of_space view
  have cap : (Fread.dst c).toNat+(Fread.size c).toNat≤Memory.userLimit := by
    rw [null]; change 0+(Fread.size c).toNat≤Memory.userLimit
    have : 28≤Memory.userLimit := by decide
    omega
  have fpFloor := nullPageBelowFile h hole
  obtain ⟨addr,_,length,_⟩ := callbackPositions child cap pos
  rw [null] at addr
  change (word d.args 6).toNat=0 at addr
  change ReadRequest.directLength d=(Fread.size c).toNat-0-1 at length
  have alloc : (Fread.fp c).toNat+1264≤Memory.userLimit := h.allocated.1
  have buf : (regularBuf c).toNat=(Fread.fp c).toNat+240 := toNat_add_ofNat alloc (by decide : 240<1264)
  have low := win.low
  have top := win.high
  have gap := h.offStack
  change (Fread.fp c).toNat+1264≤(c.rsp-BitVec.ofNat 64 2208).toNat ∨
    (c.rsp-BitVec.ofNat 64 2208).toNat+(2208+above)≤(Fread.fp c).toNat at gap
  rw [win.base] at gap
  have slot (i : ReadFile.EpilogueSlot) : (StackWords.slot d i).toNat=c.rsp.toNat-(80+8*i.val) := by
    change (d.rsp-BitVec.ofNat 64 (8*i.val)).toNat=_
    rw [callbackSlot child]; exact win.at_ (by have := i.isLt; omega)
  have rb : Readable c.mem (regularBuf c) 1024 := by rcases h.regular with rfl|rfl <;> exact h.rep.bufRead
  refine ⟨(win.lower (by decide : 80≤2208)).room d child.sp rfl (by decide : 8*8≤2208-80) (by omega),?_,?_,?_,
    ⟨by omega,Accessible.of_space' view (rb.sub (b:=regularBuf c) (k:=1) (Nat.le_refl _) (Nat.add_le_add_left (by decide : 1≤1024) _)).2⟩,
    view ▸ hole⟩
  · intro i r hr
    have := slot i; have := i.isLt
    rcases List.mem_cons.mp hr with rfl|hr
    · exact win.injective.apart (by omega) (by dsimp only [Prod.fst,Prod.snd]; omega) (by right; dsimp only [Prod.fst,Prod.snd]; omega)
    · obtain rfl := List.mem_singleton.mp hr
      apply win.injective.apart (by omega) (by dsimp only [Prod.fst,Prod.snd]; omega)
      change (StackWords.slot d i).toNat+8≤(regularBuf c).toNat ∨ (regularBuf c).toNat+1024≤(StackWords.slot d i).toNat
      omega
  · intro r hr; rw [child.file]
    rcases List.mem_cons.mp hr with rfl|hr
    · apply win.injective.apart (by dsimp only [Prod.fst,Prod.snd]; omega) (by omega)
      left; change (word d.args 6).toNat+ReadRequest.directLength d≤(Fread.fp c).toNat; omega
    · obtain rfl := List.mem_singleton.mp hr
      apply win.injective.apart (by dsimp only [Prod.fst,Prod.snd]; omega) (by omega)
      right; change (Fread.fp c).toNat+232≤(regularBuf c).toNat; omega
  · intro i; rw [child.file]; change Apart d.mem (d.rsp-BitVec.ofNat 64 (8*i.val)) 8 (Fread.fp c) 232
    rw [callbackSlot child]; exact Apart.of_space' view (h.stackFile (by have := i.isLt; omega) (by omega))

end ProvableZdr.Llama2c.BuildTokenizer.Build
