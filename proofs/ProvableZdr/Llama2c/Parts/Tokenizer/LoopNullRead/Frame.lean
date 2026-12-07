import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.Ready
import ProvableZdr.Llama2c.BuildTokenizer.Machine.NullReturn
import ProvableZdr.Llama2c.BuildTokenizer.Machine.NullCall

/-! The memory frame of a returning null read.

Only an empty window returns. Its writes are the prologue's saves and the
FILE orientation, the mode helper's link and FILE fields, the callback's
link slot and its footprint (its frame, the FILE fields and buffer, errno),
then expiries: all inside `freadWrites`. The FILE keeps its cursors and list
links; its read window stays consumed. -/

namespace ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.StackWords ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Musl.Stdio.ReadRequest
open ProvableZdr.Llama2c.BuildTokenizer ProvableZdr.Llama2c.BuildTokenizer.Machine
open ProvableZdr.Llama2c.Musl.Stdio.Fread hiding LiveFrame RefillStep History Result RefillRoom RegularReady regularSpec
  regularLoop regular_budget regular_contract loopBudget

set_option maxRecDepth 16000

private def Covers' (W W' : List Range) : Prop :=
  ∀ w ∈ W, w ∈ W' ∨ ∃ w' ∈ W', w'.1.toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ w'.1.toNat + w'.2 ∧
    w'.1.toNat + w'.2 ≤ Memory.userLimit

private theorem widen' {m m' : KernelData} {W W' : List Range}
    (h : Basic.Frame.Survives m m' W) (cov : Covers' W W') :
    Basic.Frame.Survives m m' W' := by
  have sub {a : BitVec 64} {n : Nat} (hap : ∀ w ∈ W', Apart m a n w.1 w.2) : ∀ w ∈ W, Apart m a n w.1 w.2 := by
    intro w hw
    rcases cov w hw with mem | ⟨w', hw', h1, h2, h3⟩
    · exact hap w mem
    · exact (hap w' hw').sub h3 h1 h2
  exact ⟨fun a lo mapped hap => h.mapping a lo mapped (sub hap), fun a lo mapped hap => h.bytes a lo mapped (sub hap)⟩

private theorem coversAppend {W₁ W₂ W' : List Range} (h₁ : Covers' W₁ W') (h₂ : Covers' W₂ W') :
    Covers' (W₁ ++ W₂) W' := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact h₁ w h
  · exact h₂ w h

/-- Address bounds of the call. -/
structure NBounds (c : Call) : Prop where
  sp : 256 ≤ c.rsp.toNat
  top : c.rsp.toNat + 8 ≤ Memory.userLimit
  fp : (fp c).toNat + allocationBytes ≤ Memory.userLimit
  dst : (dst c).toNat + (size c).toNat ≤ Memory.userLimit
  pos : 0 < (size c).toNat

local macro "cov_omega" : tactic =>
  `(tactic| (simp only [Call.rsp, slot, ReadFile.linkSlot, ReadReply.lastByte, ReadRequest.directLength,
      Fin.val_ofNat, Nat.reduceMod, Nat.reduceMul, childSlot, flag, lengthSlot, callSlot, fp, dst, size,
      Memory.userLimit, Musl.Stdio.allocationBytes, Musl.Stdio.fileBytes, Musl.Stdio.ungetBytes,
      Musl.Stdio.bufferBytes] at *; bv_omega))

private theorem initCovers {c} (b : NBounds c) :
    Covers' (regions c initialRegions) (Basic.Frame.freadWrites c) := by
  have := b.sp; have := b.top; have := b.fp
  intro w hw
  simp only [regions, initialRegions, savedRegions, List.map, List.cons_append, List.nil_append, Region.range,
    List.mem_cons, List.not_mem_nil, or_false, slot,
    show ((1 : Fin 7) : Nat) = 1 from rfl, show ((2 : Fin 7) : Nat) = 2 from rfl,
    show ((3 : Fin 7) : Nat) = 3 from rfl, show ((4 : Fin 7) : Nat) = 4 from rfl,
    show ((5 : Fin 7) : Nat) = 5 from rfl, show ((6 : Fin 7) : Nat) = 6 from rfl] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (refine .inr ⟨_, List.mem_cons_self, ?_⟩; cov_omega)
    | (refine .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩; cov_omega)

private theorem modeCovers {c} (b : NBounds c) : Covers' (modeWrites c) (Basic.Frame.freadWrites c) := by
  have := b.sp; have := b.top; have := b.fp
  intro w hw
  simp only [modeWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact .inr ⟨_, List.mem_cons_self, by cov_omega⟩
  · exact .inr ⟨_, List.mem_cons_self, by cov_omega⟩
  · exact .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by cov_omega⟩

private theorem linkCovers {c} (b : NBounds c) : Covers' [(childSlot c, 8)] (Basic.Frame.freadWrites c) := by
  have := b.sp; have := b.top
  intro w hw
  obtain rfl := List.mem_singleton.mp hw
  exact .inr ⟨_, List.mem_cons_self, by cov_omega⟩

/-- The empty-window mode helper's result. -/
private theorem modeSurvives {c o} (b : NBounds c) (mode : ModeResult c (marked c) o) :
    Basic.Frame.Survives c.mem o.store (Basic.Frame.freadWrites c) ∧ Memory.space o.store = Memory.space c.mem := by
  have init := initialFrame c
  refine ⟨widen' ((Basic.Frame.Survives.ofKeptBytes init).trans init.space
      (Basic.Frame.Survives.ofKeptBytes mode.frame)) (coversAppend (initCovers b) (modeCovers b)),
    mode.frame.space.trans init.space⟩

/-- The callback's caller store. -/
private theorem linkSurvives {c o x inner} (b : NBounds c) (mode : ModeResult c (marked c) o)
    (child : DataChild c 0 x o.store inner) :
    Basic.Frame.Survives c.mem inner.mem (Basic.Frame.freadWrites c) ∧ Memory.space inner.mem = Memory.space c.mem := by
  obtain ⟨S, sp⟩ := modeSurvives b mode
  have link : KeptBytes o.store inner.mem [(childSlot c, 8)] := child.memory ▸ KeptBytes.store _ _ _
  exact ⟨widen' (S.trans sp (Basic.Frame.Survives.ofKeptBytes link)) (coversAppend (fun _ hw => .inl hw) (linkCovers b)),
    link.space.trans sp⟩

private theorem timerReturnSurvives {a : NullCallback.Activation} {o rs}
    (r : NullCallback.Timer.Ready a) (p : NullCallback.Timer.spec.post a o rs) :
    Basic.Frame.Survives a.caller.mem o.store (ReadFile.footprint a.caller a.buf) ∧
      Memory.space o.store = Memory.space a.caller.mem := by
  obtain ⟨_, _, _, sp, ld⟩ := NullCallback.Timer.returnMemory r p
  refine ⟨⟨fun _ _ _ _ => by rw [sp], fun x lo _ hap => ?_⟩, sp⟩
  have e := memByte_of_memLoad_eq (ld x 8 (by change x.toNat + 1 ≤ _; omega) hap) 0 (by decide)
  simpa using e

/-- The callback branch keeps every byte outside `freadWrites`. -/
private theorem callbackSurvives {c a o rs} (b : NBounds c) (ready : NullRead.EmptyReady c)
    (hfs : ∀ w ∈ Basic.Frame.freadWrites c, Apart c.mem (word c.args 53) 8 w.1 w.2)
    (refill : NullRead.Refill c a) (post : NullCallback.Timer.spec.post a o rs) :
    Basic.Frame.Survives c.mem o.store (Basic.Frame.freadWrites c) ∧ Memory.space o.store = Memory.space c.mem := by
  obtain ⟨u, v, mode, _, regs, child⟩ := refill.site
  have rdy := refill.ready
  obtain ⟨S1, spInner⟩ := linkSurvives b mode child
  have room := ready.room
  have rep' := (mode.stream room ready.stream).1
  have buf : a.buf = fp c + BitVec.ofNat 64 (Musl.Stdio.fileBytes + Musl.Stdio.ungetBytes) := by
    have b1 := rdy.input.buffer
    rw [child.file, child.memory] at b1
    have b2 : field (memStore u.store (childSlot c) dataPC) (fp c) 88 64 = field u.store (fp c) 88 64 := by
      unfold field
      apply (KeptBytes.store u.store (childSlot c) dataPC).load (room.file.readAt 88 8 (by decide) (by decide)).1
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact Apart.of_space' mode.frame.space (room.file.apartFrame room.linkFile 88 8 (by decide) (by decide)).symm
    rw [← b1, b2, rep'.buf]
    rfl
  have fs : word a.caller.args 53 = word c.args 53 :=
    congrArg Prod.fst (child.saved.2.2.2.2.2.2.trans regs.ctrl)
  have fsRead := rdy.scratch.fs
  rw [fs] at fsRead
  have Kp := ReadRequest.frame a.caller a.buf
  have mappedFs : Basic.Frame.Mapped c.mem (word c.args 53) 8 := by
    have r := Basic.Frame.Mapped.of_readable fsRead
    exact ⟨r.1, fun i hi => by rw [← spInner]; exact r.2 i hi⟩
  have csp := child.sp
  have := b.sp; have := b.top; have := b.fp; have := b.dst; have := b.pos
  have errno : Musl.errnoSlot (ReadRequest.prepared a.caller a.buf) (word a.caller.args 53) =
      Musl.errnoSlotOf c.args c.mem := by
    have e2 := S1.load (n := 64) mappedFs hfs
    have e1 : memLoad (ReadRequest.prepared a.caller a.buf) (word c.args 53) 64 =
        memLoad a.caller.mem (word c.args 53) 64 := by
      refine Kp.load fsRead.1 ?_
      intro w hw
      simp only [ranges, ReadRequest.spills, List.map, List.mem_cons, List.not_mem_nil, or_false] at hw
      have st := Apart.of_space' spInner (hfs _ List.mem_cons_self)
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact st.sub (by cov_omega) (by cov_omega) (by cov_omega)
    show memLoad _ (word a.caller.args 53) 64 + 0x34 = memLoad c.mem (word c.args 53) 64 + 0x34
    rw [fs, e1, e2]
  obtain ⟨Spost, spPost⟩ := timerReturnSurvives rdy post
  have cd := child.dest; have cc := child.count; have cf := child.file
  have fc : Covers' (ReadFile.footprint a.caller a.buf) (Basic.Frame.freadWrites c) := by
    intro w hw
    simp only [ReadFile.footprint, ReadFile.userRanges, ReadFile.fillWrites, ReadFile.scratchRanges,
      ReadFile.kernelWrites, errno, ranges, ReadRequest.spills, List.map, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (refine .inl ?_; simp only [Basic.Frame.freadWrites, List.mem_cons, List.not_mem_nil, or_false, or_true]; done)
      | (refine .inr ⟨_, List.mem_cons_self, ?_⟩; cov_omega)
      | (refine .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩; cov_omega)
      | (refine .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩; cov_omega)
  exact ⟨widen' (S1.trans spInner Spost) (coversAppend (fun _ hw => .inl hw) fc), spPost.trans spInner⟩

/-- **The frame of a returning null read.** -/
theorem nullFrame {c o rs} (b : NBounds c) (pre : NullRead.spec.pre c c.args c.mem)
    (hfs : ∀ w ∈ Basic.Frame.freadWrites c, Apart c.mem (word c.args 53) 8 w.1 w.2)
    (post : NullRead.spec.post c o rs) :
    Basic.Frame.Survives c.mem o.store (Basic.Frame.freadWrites c) ∧ Memory.space o.store = Memory.space c.mem := by
  obtain ⟨empty, nominal, _, _, _, short, finalTimes, _⟩ := post
  have ready : NullRead.EmptyReady c := by
    have h := pre.2; rw [ite_eq_left empty] at h; exact h
  have hNom : Basic.Frame.Survives c.mem nominal.store (Basic.Frame.freadWrites c) ∧
      Memory.space nominal.store = Memory.space c.mem := by
    cases short with
    | sticky o mode _ store => rw [store]; exact modeSurvives b mode
    | callback refill result store => rw [store]; exact callbackSurvives b ready hfs refill result
  obtain ⟨S, sp⟩ := hNom
  have spFin : Memory.space o.store = Memory.space nominal.store := congrArg (·.getD {}) finalTimes.memory.1
  refine ⟨⟨fun a lo mapped hap => by rw [spFin]; exact S.mapping a lo mapped hap,
    fun a lo mapped hap => (Basic.Frame.Survives.memByte_congr finalTimes.memory.1 finalTimes.memory.2.1 a).trans
      (S.bytes a lo mapped hap)⟩, spFin.trans sp⟩

end ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead
