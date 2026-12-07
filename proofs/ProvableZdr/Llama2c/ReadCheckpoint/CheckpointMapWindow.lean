import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReopened
import ProvableZdr.Llama2c.ReadCheckpoint.StdioLayout
import ProvableZdr.Llama2c.Musl.Stdio.ExitPending

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- All addresses used after ftell fit between the reader's reused CALL slot
    and the end of the transformer's file-size word (offset 480). -/
structure MapWindow (k : KernelData) (sp : Ptr) : Prop where
  window : Window k sp 2208 488
  upper : Writable code k sp 488
  tls : Tls k 0x418078 sp 2208 488
  self : memLoad k 0x418078 64 = 0x418078

namespace MapWindow
variable {k : KernelData} {sp : Ptr} (h : MapWindow k sp)
include h

theorem addr {i : Nat} (hi : i < 488) : (sp+BitVec.ofNat 64 i).toNat = sp.toNat+i :=
  toNat_add_ofNat h.window.high hi

theorem read {i n : Nat} (start : i < 488) (finish : i+n ≤ 488) :
    Readable k (sp+BitVec.ofNat 64 i) n := by
  apply h.window.read.sub <;> rw [h.window.base,h.addr start] <;> have := h.window.low <;> omega

theorem write {i n : Nat} (start : i < 488) (finish : i+n ≤ 488) :
    Writable code k (sp+BitVec.ofNat 64 i) n := h.upper.sub (by rw [h.addr start]; omega) (by rw [h.addr start]; omega)

theorem apart {i j n m : Nat} (a : i < 488) (b : j < 488) (a' : i+n ≤ 488) (b' : j+m ≤ 488)
    (sep : i+n ≤ j ∨ j+m ≤ i) : Apart k (sp+BitVec.ofNat 64 i) n (sp+BitVec.ofNat 64 j) m := by
  apply h.window.injective.apart (h.read a a').1 (h.read b b').1
  change _+n ≤ _ ∨ _+m ≤ _; rw [h.addr a,h.addr b]; omega

theorem outside {a : Ptr} {n i m : Nat} (out : Outside sp 2208 488 a n) (start : i < 488) (finish : i+m ≤ 488) :
    Apart k a n (sp+BitVec.ofNat 64 i) m := by
  apply h.window.injective.apart out.1 (h.read start finish).1
  change a.toNat+n ≤ _ ∨ _+m ≤ a.toNat; rw [h.addr start]; rcases out.2 with lo|hi <;> omega

theorem errno : Musl.errnoSlot k 0x418078 = 0x4180ac := by unfold Musl.errnoSlot; rw [h.self]; rfl

theorem ofMemory {m : KernelData} (space : Memory.space m = Memory.space k)
    (word : memLoad m 0x418078 64 = memLoad k 0x418078 64) : MapWindow m sp := by
  have e : Musl.errnoSlot m 0x418078 = Musl.errnoSlot k 0x418078 := by unfold Musl.errnoSlot; rw [word]
  exact ⟨h.window.of_space space,Musl.Stdio.Exit.writableOfSpace space h.upper,
    ⟨Musl.Stdio.Exit.readableOfSpace space h.tls.fsRead,h.tls.fsOut,e ▸ Musl.Stdio.Exit.writableOfSpace space h.tls.errnoWrite,
      e ▸ h.tls.errnoOut⟩,word.trans h.self⟩

theorem store {n i : Nat} (v : BitVec n) (start : i < 488) (finish : i+n/8 ≤ 488) :
    MapWindow (memStore k (sp+BitVec.ofNat 64 i) v) sp := by
  have w := KeptBytes.store k (sp+BitVec.ofNat 64 i) v
  exact h.ofMemory w.space (w.load h.tls.fsRead.1 (fun r hr => List.mem_singleton.mp hr ▸ h.outside h.tls.fsOut start finish))

omit h in
theorem wrapper {c : Call} (here : MapWindow c.mem c.rsp) (ready : Musl.CallsReady c.mem)
    (fs : word c.args 53 = 0x418078) (ret : c.Returnable) {depth : Nat} (fit : depth ≤ 2208) :
    Musl.WrapperEntry code c.args c.mem depth := by
  let w := here.window
  have span : InWindow c.rsp 2208 488 ((Musl.wrapperFrame c.args depth).1,depth+8) :=
    ⟨depth,fit,by dsimp only; omega,rfl⟩
  refine ⟨ready,codeLow,ret.1,ret.2,⟨w.writeAt fit (Nat.le_refl _),w.readAt fit (Nat.le_add_right ..)⟩,
    fun x y _ _ ne cell => w.injective x y trivial trivial ne cell,?_,?_,?_,?_,?_⟩
  · change Readable c.mem (word c.args 53) 8; rw [fs]; exact here.tls.fsRead
  · change Apart c.mem (word c.args 53) 8 _ _; rw [fs]; exact w.outApart here.tls.fsOut span
  · change Writable code c.mem (Musl.errnoSlot c.mem (word c.args 53)) 4; rw [fs]; exact here.tls.errnoWrite
  · change Apart c.mem (Musl.errnoSlot c.mem (word c.args 53)) 4 _ _; rw [fs]; exact w.outApart here.tls.errnoOut span
  · change Apart c.mem (word c.args 53) 8 (Musl.errnoSlot c.mem (word c.args 53)) 4
    rw [fs,here.errno]; exact w.injective.apart (by decide) (by decide) (by unfold NumDisjoint; decide)

omit h in
theorem reopened {c : Call} {o inode} (w : MapWindow c.mem c.rsp) (out : RawReopenFrame c o inode)
    (fs : word c.args 53 = 0x418078) : MapWindow o.store c.rsp := by
  apply w.ofMemory out.space
  apply out.wordAt _ w.tls.fsRead.1
  · exact w.window.outApart w.tls.fsOut ⟨Musl.openDepth,by decide,by change 128 ≤ 128 + 488; decide,rfl⟩
  · change Apart c.mem _ 8 (Musl.errnoSlot c.mem (word c.args 53)) 4
    rw [fs,w.errno]; exact w.window.injective.apart (by decide) (by decide) (by unfold NumDisjoint; decide)

end MapWindow
end ProvableZdr.Llama2c.ReadCheckpoint
