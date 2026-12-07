import ProvableZdr.Llama2c.BuildTokenizer.BuildHeaderEntry
import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordLoads

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng BytePieces
open Basic.Frame (Survives freadWrites)
set_option maxRecDepth 6000

/-- The successful fopen and header read preserve every retained stack word
    disjoint from the four-byte maximum piece length. -/
theorem BeforeMainOpen.headerLoad {e pages caller c keep v m w o rs x prior args next H k bits}
    (h : BeforeMainOpen e caller c keep v m) (arg : OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs) (nz : word o.values 0≠0)
    (reached : MainHeader e caller c x o.store prior) (issued : ReadArgs .header x args o.store)
    (g : EnteredItem e pages H caller (readCtx .header x args o.store) (recordKeep caller) 0 0)
    (frame : Survives (readCtx .header x args o.store).mem next (freadWrites (readCtx .header x args o.store)))
    (depth : k≤1048) (pos : 0<bits/8) (fits : bits/8≤k+56) (sep : 572+bits/8≤k ∨ k≤568) :
    memLoad next (caller.rsp-BitVec.ofNat 64 k) bits=memLoad (openedMem v m) (caller.rsp-BitVec.ofNat 64 k) bits := by
  let d := readCtx .header x args o.store
  have num : (Fread.size d).toNat=4 := (show Fread.size d=4 from issued.size) ▸ rfl
  have guard : slot x=caller.rsp-1056 := by unfold slot; rw [reached.regs.stack]; bv_omega
  have dst : Fread.dst d=caller.rsp-572 := by
    change word args 7=_; rw [issued.dst]; change word x 5+28=_; rw [reached.regs.object]; bv_omega
  have win := reached.window
  have low := win.low
  have high := win.high
  have link : (slot x).toNat=caller.rsp.toNat-1056 := guard ▸ win.at_ (by decide : 1056≤32712)
  have dstN : (Fread.dst d).toNat=caller.rsp.toNat-572 := dst ▸ win.at_ (by decide : 572≤32712)
  have fr : KeptBytes o.store d.mem [(slot x,8)] := KeptBytes.store _ _ Field.header.pc
  have addr := win.at_ (k:=k) (by omega)
  have read := win.readAt (k:=k) (n:=bits/8) (by omega) fits
  have start := fr.load (n:=bits) read.1 (fun z hz => by
    obtain rfl := List.mem_singleton.mp hz
    apply win.injective.apart read.1 (by change (slot x).toNat+8≤Memory.userLimit; omega)
    right; change (slot x).toNat+8≤(caller.rsp-BitVec.ofNat 64 k).toNat; omega)
  have through := g.stackLoad (k:=k) (bits:=bits) frame (by omega) fits (by
    change (caller.rsp-BitVec.ofNat 64 k).toNat+bits/8≤(Fread.dst d).toNat ∨ (Fread.dst d).toNat+(Fread.size d).toNat≤(caller.rsp-BitVec.ofNat 64 k).toNat
    omega)
  have loc : (caller.rsp-1056)+BitVec.ofNat 64 (1056-k)=caller.rsp-BitVec.ofNat 64 k := by
    have eq := congrArg (BitVec.ofNat 64) (show (1056-k)+k=1056 by omega)
    rw [BitVec.ofNat_add] at eq; bv_omega
  have op := h.fopenLoad (off:=1056-k) (bits:=bits) arg reply nz (by omega) pos (by omega)
  rw [loc] at op
  exact through.trans (start.trans op)

end ProvableZdr.Llama2c.BuildTokenizer.Build
