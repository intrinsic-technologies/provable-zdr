import ProvableZdr.Llama2c.Musl.Stdio.FcloseGeometry
import ProvableZdr.Llama2c.Musl.Stdio.HeapKeptRange

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev statics : List (Ptr × FileKind) := [(stdin,.stdin),(stdout,.stdout),(stderr,.stderr)]
abbrev staticObjects : List Range := [(stdin,fileBytes),(stdout,fileBytes),(stderr,fileBytes),
  (0x4177c8,8),(0x4177e0,1032),(0x417c00,1032)]

structure StaticRoom (a : Context) : Prop where
  fixed : ∀ r∈staticObjects, FileHeap.Foreign a.E r.1 r.2
  buffer : ∀ p kind, (p,kind)∈statics → FileHeap.Foreign a.E (kind.buffer p) kind.capacity
  keep : ∀ p kind, (p,kind)∈statics → (p,fileBytes)∈a.keep
  header : ∀ p kind, (p,kind)∈statics → Retained a p fileBytes
  globals : ∀ p bits, (p,bits)∈Refill.globalWords → FileHeap.Foreign a.E p (bits/8)
  cells : ∀ p bits, (p,bits)∈Refill.globalWords → p≠ListAdd.head → FileHeap.Covered a.keep p (bits/8) ∧ Retained a p (bits/8)

theorem Retained.sub {a p n} (h : Retained a p n) (low : p.toNat+n≤Memory.userLimit) (off len : Nat)
    (pos : 0<len) (fits : off+len≤n) : Retained a (p+BitVec.ofNat 64 off) len := by
  have addr := toNat_add_ofNat low (show off<n by omega)
  have part {x s} (sep : Apart a.caller.mem p n x s) : Apart a.caller.mem (p+BitVec.ofNat 64 off) len x s :=
    (sep.symm.sub low (by rw [addr]; omega) (by rw [addr]; omega)).symm
  exact ⟨fun f hf w hw => part (h.flush f hf w hw),fun f cb hf hc => part (h.close f cb hf hc),
    fun w hw => part (h.release w hw)⟩

theorem StaticRoom.field {a tid o rs} (g : StaticRoom a) (out : Outcome a tid o rs) {p kind}
    (mem : (p,kind)∈statics) (rep : FileRep a.caller.mem p kind) (off bits : Nat) (inside : (off,bits)∈repWords) :
    Stdio.field o.store p off bits=Stdio.field a.caller.mem p off bits := by
  have h := repWordsFit _ inside
  have low := rep.readable.1
  have addr := toNat_add_ofNat low (show off<fileBytes by omega)
  exact out.field (.inl (g.keep p kind mem)) h.2 (by rw [addr]; omega) ((g.header p kind mem).sub low off _ h.1 h.2)

theorem StaticRoom.stream {a tid o rs H'} (g : StaticRoom a) (out : Outcome a tid o rs) (view : FreeView a o.store H')
    {p kind} (mem : (p,kind)∈statics) (rep : FileRep a.caller.mem p kind) : FileRep o.store p kind := by
  have hd : (p,fileBytes)∈staticObjects := by
    simp only [statics,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have fixed := g.fixed _ hd
  have buf := g.buffer _ _ mem
  exact rep.words (view.read _ _ fixed rep.readable) (view.write _ _ fixed rep.writable)
    (view.read _ _ buf rep.bufRead) (view.write _ _ buf rep.bufWrite) (g.field out mem rep)

theorem StaticRoom.cell {a tid o rs} (g : StaticRoom a) (out : Outcome a tid o rs) {p bits}
    (mem : (p,bits)∈Refill.globalWords) (ne : p≠ListAdd.head) :
    memLoad o.store p bits=memLoad a.caller.mem p bits := by
  have low : ∀ r∈Refill.globalWords, r.1.toNat+r.2/8≤Memory.userLimit := by decide +kernel
  obtain ⟨kept,away⟩ := g.cells p bits mem ne
  obtain ⟨base,size,off,member,addr,fit⟩ := kept
  have h := out.field (bits:=bits) (.inl member) fit (addr ▸ low _ mem) (addr ▸ away)
  simpa only [Stdio.field,←addr] using h

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
