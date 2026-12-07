import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordRanges

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng
open Basic.Frame (Mapped Survives freadWrites)
set_option maxRecDepth 6000

/-- Object fields, saves and words in the caller frame are above libc's
    scratch. Only a read destination in that same frame can overwrite them. -/
theorem EnteredItem.stackLoad {e pages H caller c keep pos left m k bits}
    (g : EnteredItem e pages H caller c keep pos left) (frame : Survives c.mem m (freadWrites c))
    (depth : k≤1048) (fits : bits/8≤k+56)
    (dst : NumDisjoint (caller.rsp-BitVec.ofNat 64 k,bits/8) (Fread.dst c,(Fread.size c).toNat)) :
    memLoad m (caller.rsp-BitVec.ofNat 64 k) bits=memLoad c.mem (caller.rsp-BitVec.ofNat 64 k) bits := by
  let p := caller.rsp-BitVec.ofNat 64 k
  have win := g.heap.window
  have low := win.low
  have high := win.high
  have addr : p.toNat=caller.rsp.toNat-k := win.at_ (by omega)
  have rsp : c.rsp.toNat=caller.rsp.toNat-1056 := g.sp ▸ win.at_ (by decide : 1056≤32712)
  have near : Within (p,bits/8) (windowRange c.rsp 2208 1112) := by
    change (c.rsp-BitVec.ofNat 64 2208).toNat≤p.toNat ∧ p.toNat+bits/8≤(c.rsp-BitVec.ofNat 64 2208).toNat+(2208+1112)
    rw [g.window.base]; omega
  have file := (g.file.streams.heapFiles ⟨Fread.fp c,.tokenizer⟩ List.mem_cons_self).2.1
  have self (x : Range) : Within x x := ⟨Nat.le_refl _,Nat.le_refl _⟩
  apply frame.load (Mapped.of_readable (win.readAt (k:=k) (by omega) fits))
  intro w hw
  apply win.injective.apart (by change p.toNat+bits/8≤Memory.userLimit; omega) (g.safeWrites w hw).1
  simp only [freadWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · right
    change (c.rsp-BitVec.ofNat 64 256).toNat+256≤p.toNat
    rw [g.window.at_ (by decide : 256≤2208)]; omega
  · exact NumDisjoint.within near (self _) (alloc_foreign g.heap.inv file g.layout.stackForeign).symm
  · exact dst
  · have err : Musl.errnoSlotOf c.args c.mem=0x4180ac := by
      change Musl.errnoSlot c.mem (word c.args 53)=_
      unfold Musl.errnoSlot; rw [g.fs,g.heap.errno.2.1,g.layout.tpEq]; decide
    rw [err]
    right; change 0x4180ac+4≤p.toNat
    have base := g.layout.stackBase; omega

/-- The call instruction itself writes one return word immediately below
    every tracked caller slot. -/
theorem RecordRegs.guardLoad {caller i fp tp v m c f w k bits}
    (r : RecordRegs caller i fp tp v) (win : Window (f.store v m) caller.rsp 32712 56)
    (isCall : c=readCtx f v w m) (depth : k≤1048) (fits : bits/8≤k+56) :
    memLoad c.mem (caller.rsp-BitVec.ofNat 64 k) bits=memLoad (f.store v m) (caller.rsp-BitVec.ofNat 64 k) bits := by
  subst c
  have fr : KeptBytes (f.store v m) (readCtx f v w m).mem [(slot v,8)] := KeptBytes.store _ _ f.pc
  have low := win.low
  have high := win.high
  have addr := win.at_ (k:=k) (by omega)
  have link := win.at_ (k:=1056) (by decide)
  apply fr.load (by omega)
  intro y hy; obtain rfl := List.mem_singleton.mp hy
  rw [r.guard]
  apply win.injective.apart (by omega) (by change (caller.rsp-BitVec.ofNat 64 1056).toNat+8≤Memory.userLimit; omega)
  right; change (caller.rsp-BitVec.ofNat 64 1056).toNat+8≤(caller.rsp-BitVec.ofNat 64 k).toNat; omega

end ProvableZdr.Llama2c.BuildTokenizer.Build
