import ProvableZdr.Llama2c.Main.Startup.MainHandoff

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Span

namespace MainInput

variable {s : KernelState} {c : InitLibcCall} {o rs d} (h : Input s c)
    (init : Initialized s c o rs) (main : MainInput s o d)
include h init main

theorem space : Memory.space d.mem = Memory.space s.external := by
  obtain ⟨n,xs,early,late⟩ := main.memory
  exact (congrArg (fun x => x.getD {}) late.memory.1).trans ((Constructor.Window.writes xs).space.trans
    ((congrArg (fun x => x.getD {}) early.memory.1).trans (init.frame.1.trans h.memory.space)))

omit init main in
/-- The pushes before __init_libc lie above the entire writable image. -/
theorem beforeInit {a : BitVec 64} {bits : Nat} (low : a.toNat + bits/8 ≤ 0x419000) :
    memLoad c.mem a bits = memLoad s.external a bits := by
  have high := h.high
  have top := h.tables.range
  apply h.memory.load_disj (h.injective.of_space h.memory.space.symm) (by change _≤0x800000000000; omega)
  intro w mem
  simp only [entryWrites,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl <;>
    constructor <;> first | (change (_ : BitVec 64).toNat+8≤_; bv_omega) |
      (apply Or.inl; change a.toNat+bits/8≤(_ : BitVec 64).toNat; bv_omega)

/-- Constructor writes and timer expiries preserve static data in the reached main store. -/
theorem afterInit {a : BitVec 64} {bits : Nat} (low : a.toNat + bits/8 ≤ 0x419000) :
    memLoad d.mem a bits = memLoad o.store a bits := by
  obtain ⟨n,xs,early,late⟩ := main.memory
  rw [memLoad_of_memory late.memory.1 late.memory.2.1]
  have sp := (congrArg (fun x => x.getD {}) early.memory.1).trans init.frame.1
  have win : Constructor.Window (Boot.initialRsp s) n :=
    ⟨h.stack.ofSpace sp,h.injective.of_space sp,h.high,by have := h.tables.range; omega⟩
  refine ((Constructor.Window.writes xs).load_disj win.inj (by change _≤0x800000000000; omega) ?_).trans
    (memLoad_of_memory early.memory.1 early.memory.2.1 _ _)
  intro w member
  obtain ⟨⟨i,v⟩,_,rfl⟩ := List.mem_map.mp member
  have address := win.address i
  have top := win.top
  have high := win.high
  have bound := i.isLt
  constructor
  · change (Constructor.addr _ i).toNat+8≤_; omega
  · apply Or.inl
    change a.toNat+bits/8≤(Constructor.addr _ i).toNat
    omega

/-- A word disjoint from both initializer footprints has its launch value at main. -/
theorem staticWord (a : BitVec 64) (low : a.toNat+8 ≤ 0x419000)
    (libc : libcWrites.all (separate (.fixed a.toNat 8)) = true)
    (tls : tlsWrites.all (separate (.fixed a.toNat 8)) = true) :
    memLoad d.mem a 64 = memLoad s.external a 64 := by
  have valid : (.fixed a.toNat 8 : Span).valid = true := decide_eq_true low
  have apart (xs : List Span) (good : xs.all Span.valid = true) (disj : xs.all (separate (.fixed a.toNat 8)) = true) :
      ApartAll c.mem [a] (xs.map (atRsp (Boot.initialRsp s))) := by
    rintro b mem w written
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp written
    simpa only [atRsp,BitVec.ofNat_toNat,BitVec.setWidth_eq] using
      Span.apart h valid (List.all_eq_true.mp good z hz) (List.all_eq_true.mp disj z hz)
  have frame : c.CallerFrame syms [a] := by
    refine ⟨?_,?_,fun sec => (h.tables.plain sec).elim⟩
    · rw [writeSpans h]; exact apart _ (by decide) libc
    · intro args m atTls
      rw [tlsWriteSpans h atTls]
      exact fun b hb w hw => Apart.of_space' atTls.kept.bytes.1 (apart _ (by decide) tls b hb w hw)
  exact (afterInit h init main low).trans (((frame.preserved init.post).2 _ (.head _)
    (by change _≤0x800000000000; omega)).trans (beforeInit h low))

end MainInput
end ProvableZdr.Llama2c.Main.Startup
