import ProvableZdr.Llama2c.Main.Startup.ShutdownTid

namespace ProvableZdr.Llama2c.Main.Startup

open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl

/-- The init_libc, TLS and constructor writes leave intact an eight-byte
    stack word whose upper end lies below their deepest write. -/
theorem MainInput.deepStackWord {s c o rs d} (h : Input s c) (init : Initialized s c o rs)
    (main : MainInput s o d) (depth : Nat) (below : 480 ≤ depth) (within : depth ≤ 4096) :
    let p := Boot.initialRsp s - BitVec.ofNat 64 depth
    memLoad d.mem p 64 = memLoad s.external p 64 := by
  let raw := Boot.initialRsp s
  let p := raw - BitVec.ofNat 64 depth
  have high := h.high
  have top := h.tables.range
  change 0x415de8 + 65536 ≤ raw.toNat at high
  change raw.toNat + 464 ≤ Memory.userLimit at top
  have address : p.toNat = raw.toNat - depth := Span.stackNat (by omega)
  have room : p.toNat + 8 ≤ Memory.userLimit := by omega
  have valid : (Span.stack depth 8).valid = true := by simp [Span.valid]; omega
  have apart (xs : List Span) (good : xs.all Span.valid = true)
      (disj : xs.all (Span.separate (.stack depth 8)) = true) :
      ApartAll c.mem [p] (xs.map (Span.atRsp raw)) := by
    rintro b member w written
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp written
    exact Span.apart h valid (List.all_eq_true.mp good z hz) (List.all_eq_true.mp disj z hz)
  have frame : c.CallerFrame syms [p] := by
    refine ⟨?_,?_,fun sec => (h.tables.plain sec).elim⟩
    · rw [writeSpans h]
      apply apart _ (by decide)
      simp [libcWrites,globals,Span.separate] <;> omega
    · intro args m atTls
      rw [tlsWriteSpans h atTls]
      intro b hb w hw
      apply Apart.of_space' atTls.kept.bytes.1
      apply apart _ (by decide) _ b hb w hw
      simp [tlsWrites,Span.separate] <;> omega
  have core := (frame.preserved init.post).2 p (.head _) room
  have front : memLoad c.mem p 64 = memLoad s.external p 64 := by
    apply h.memory.load_disj (h.injective.of_space h.memory.space.symm) room
    intro w member
    simp only [entryWrites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl
    all_goals
      constructor
      · change (raw - _).toNat + 8 ≤ Memory.userLimit
        bv_omega
      · left
        change p.toNat + 8 ≤ (raw - _).toNat
        bv_omega
  obtain ⟨m,xs,early,late⟩ := main.memory
  have space := (congrArg (fun z => z.getD {}) early.memory.1).trans init.frame.1
  have win : Constructor.Window raw m :=
    ⟨h.stack.ofSpace space,h.injective.of_space space,high,by omega⟩
  change memLoad d.mem p 64 = _
  rw [memLoad_of_memory late.memory.1 late.memory.2.1]
  refine ((Constructor.Window.writes xs).load_disj win.inj room ?_).trans
    ((memLoad_of_memory early.memory.1 early.memory.2.1 p 64).trans (core.trans front))
  intro w member
  obtain ⟨⟨i,v⟩,_,rfl⟩ := List.mem_map.mp member
  have pos := win.address i
  have index := i.isLt
  constructor
  · change (Constructor.addr raw i).toNat + 8 ≤ Memory.userLimit
    omega
  · left
    change p.toNat + 8 ≤ (Constructor.addr raw i).toNat
    omega

/-- The two last prompt bytes at main entry retain their values in the loaded stack. -/
theorem MainInput.promptEnds {s c o rs d} (h : Input s c) (init : Initialized s c o rs)
    (main : MainInput s o d) :
    let raw := Boot.initialRsp s
    memLoad d.mem (raw - 2753) 8 = memLoad s.external (raw - 2753) 8 ∧
    memLoad d.mem (raw - 2241) 8 = memLoad s.external (raw - 2241) 8 := by
  constructor
  · exact shutdownWordPart (Boot.initialRsp s - 2760) 7 8 (by decide) (by decide)
      (main.deepStackWord h init 2760 (by decide) (by decide)) |> fun eq =>
        (show Boot.initialRsp s - 2760 + BitVec.ofNat 64 7 = Boot.initialRsp s - 2753 by bv_omega) ▸ eq
  · exact shutdownWordPart (Boot.initialRsp s - 2248) 7 8 (by decide) (by decide)
      (main.deepStackWord h init 2248 (by decide) (by decide)) |> fun eq =>
        (show Boot.initialRsp s - 2248 + BitVec.ofNat 64 7 = Boot.initialRsp s - 2241 by bv_omega) ▸ eq

end ProvableZdr.Llama2c.Main.Startup
