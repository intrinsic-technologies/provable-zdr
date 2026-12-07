import ProvableZdr.Llama2c.BuildTokenizer.BuildMainPieceMalloc

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls

/-- Main retains the 1,112 bytes starting at the nested return address.
    The guard push and malloc preserve every byte above that return word. -/
theorem RecordRegs.mallocLoad {caller i fp tp v w m E H H' keep o}
    (r : RecordRegs caller i fp tp v) (win : Window m caller.rsp 32712 56)
    (kept : (caller.rsp-1056,1112)∈keep)
    (post : HeapPost ⟨Allocation.piece.call ⟨v,m⟩ w,E,H,tp,keep⟩ o H')
    (k bits : Nat) (pos : 0<bits/8) (fit : k+bits/8≤1104) :
    let p := word v 4+BitVec.ofNat 64 k
    memLoad o.store p bits=memLoad m p bits := by
  let guard := caller.rsp-1056
  let p := word v 4+BitVec.ofNat 64 k
  have offset : p=guard+BitVec.ofNat 64 (8+k) := by unfold p guard; rw [r.stack,BitVec.ofNat_add]; bv_omega
  have start : guard.toNat=caller.rsp.toNat-1056 := win.at_ (k:=1056) (by decide)
  have bound : guard.toNat+1112≤Memory.userLimit := by
    rw [start]; have := win.low; have := win.high; omega
  have addr : p.toNat=guard.toNat+(8+k) := by
    rw [offset]; exact toNat_add_ofNat bound (by omega : 8+k<1112)
  have low : p.toNat+bits/8≤Memory.userLimit := by rw [addr]; omega
  have gap : NumDisjoint (p,bits/8) (guard,8) := by right; change guard.toNat+8≤p.toNat; rw [addr]; omega
  have apart : Apart m p (bits/8) guard 8 := win.injective.apart low (by omega) gap
  have fr := KeptBytes.store m (slot v) (0x404499#64)
  refine (coveredLoad post (show FileHeap.Covered keep p (bits/8) from ⟨guard,1112,8+k,kept,offset,by omega⟩)
    (Nat.le_refl _)).trans (fr.load low ?_)
  intro x hx; obtain rfl := List.mem_singleton.mp hx; exact r.guard ▸ apart

end ProvableZdr.Llama2c.BuildTokenizer.Build
