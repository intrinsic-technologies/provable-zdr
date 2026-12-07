import ProvableZdr.Llama2c.ReadCheckpoint.OpenSite
import ProvableZdr.Llama2c.Calls.Outer

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

theorem entryWithin {c : Call} {above : Nat} {x : Range} (hx : x ∈ entryWrites c) :
    InWindow c.rsp 1216 above x := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
  have bounds : ∀ k ∈ entryOffsets, 8 ≤ k ∧ k ≤ 96 := by decide
  obtain ⟨lo,hi⟩ := bounds k hk
  exact ⟨k, by omega, by dsimp only; omega, rfl⟩

theorem atFopenRsp (c : Call) : (atFopen c).rsp = c.rsp - 96 := rfl

private theorem sameWindow (c : Call) (above : Nat) :
    windowRange (atFopen c).rsp 1120 (above+96) = windowRange c.rsp 1216 above := by
  unfold windowRange
  rw [atFopenRsp, BitVec.sub_sub]
  exact Prod.ext rfl (by omega)

theorem openLayout {E tp c above} (g : StdioLayout E tp c.rsp 1216 above)
    (w : Window c.mem c.rsp 1216 above) : StdioLayout E tp (atFopen c).rsp 1120 (above+96) := by
  refine ⟨g.codeEq, g.text, g.rodata, g.dataSeg, g.tpEq, ?_, ?_⟩
  · have e := sameWindow c above
    exact (congrArg (fun r : Range => FileHeap.Foreign E r.1 r.2) e).mpr g.stackForeign
  · have n : (c.rsp-96).toNat = c.rsp.toNat-96 := w.at_ (k:=96) (by decide)
    rw [atFopenRsp, n, Nat.sub_sub]
    exact g.stackBase

theorem openHeap {E H tp keep c above} (h : HeapHere E H tp keep c.mem c.rsp 1216 above) :
    HeapHere E H tp keep (entryStore c) (atFopen c).rsp 1120 (above+96) := by
  have e := sameWindow c above
  have h' := h.kept (entryFrame c) (fun _ hx => entryWithin hx)
  refine ⟨h'.window.lower (by decide : 96 ≤ 1216), h'.inv, h'.sys, h'.errno, ?_,
    e ▸ h'.stackOff, h'.tpOff, h'.errnoOff, fun z => e ▸ h'.auxv z, h'.keepOff, h'.keepMapped⟩
  unfold Outside at *
  have n : (c.rsp-96).toNat = c.rsp.toNat-96 := h.window.at_ (k:=96) (by decide)
  rw [atFopenRsp, n]
  obtain ⟨lim,lo | hi⟩ := h.tpOut <;> exact ⟨lim,by have := h.window.low; omega⟩

theorem openRoom {c above} (w : Window c.mem c.rsp 1216 above) : Room c :=
  ⟨by have := w.low; omega, w.writeAt (by decide : 96 ≤ 1216) (Nat.le_refl _)⟩

theorem openReturn {c above} (w : Window c.mem c.rsp 1216 above) :
    (atFopen c).Returnable ∧ (atFopen c).ret = 0x401f8c := by
  have wr := (openRoom w).word 96 (by decide) (by decide)
  have wr' : Writable code (saved c) (c.rsp-96) 8 := by
    simp only [saved, writable_memStore_iff]
    exact wr
  have pc : (atFopen c).ret = 0x401f8c :=
    memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr'
  exact ⟨⟨(entryFrame c).readable (w.readAt (k:=96) (n:=8) (by decide) (by omega)), pc ▸ (by decide)⟩,pc⟩

theorem openStdio {E H tp s phase c above}
    (g : StdioLayout E tp c.rsp 1216 above) (w : Window c.mem c.rsp 1216 above)
    (inv : StdioInv s (FileHeap.owns H) [] phase c.mem) :
    StdioInv s (FileHeap.owns H) [] phase (entryStore c) := by
  apply inv.afterStack (entryFrame c)
  apply stackApartData w.injective
  intro x hx
  obtain ⟨k,hk,hn,at_⟩ := entryWithin (above:=above) hx
  rw [at_,w.at_ hk]
  have := w.low; have := w.high; have := g.stackBase
  exact ⟨by omega,.inl (by omega)⟩

theorem openLiterals {E tp c above} (g : StdioLayout E tp c.rsp 1216 above)
    (w : Window c.mem c.rsp 1216 above) (lit : OpenLiterals c.mem) : OpenLiterals (entryStore c) := by
  have frame := entryFrame c
  have kept (a : Ptr) (n : Nat) (bound : a.toNat + n / 8 ≤ dataBase + dataLen) :
      memLoad (entryStore c) a n = memLoad c.mem a n := by
    have out := g.dataOut bound
    exact frame.load out.1 (fun _ hx => w.outApart out (entryWithin hx))
  exact ⟨⟨frame.readable lit.mode.tableRead, (kept _ _ (by decide)).trans lit.mode.tableHead,
    frame.readable lit.mode.modeRead, (kept _ _ (by decide)).trans lit.mode.readMode,
    (kept _ _ (by decide)).trans lit.mode.binary, (kept _ _ (by decide)).trans lit.mode.nul⟩,
    (kept _ _ (by decide)).trans lit.reader⟩

end ProvableZdr.Llama2c.ReadCheckpoint
