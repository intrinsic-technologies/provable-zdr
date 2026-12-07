import ProvableZdr.Llama2c.ReadCheckpoint.Frame.Basic
import ProvableZdr.Llama2c.Musl.Stdio.FreadRegular
import ProvableZdr.Llama2c.Musl.Stdio.FreadTimer

/-! # Regular-file `fread` keeps the caller's frame

It writes the 256 bytes below the caller's RSP (its own frame, `__toread`'s and `__stdio_read`'s),
the FILE allocation (FILE fields and the 1024-byte buffer after the unget area), the destination
and the thread's `errno` slot. -/

namespace ProvableZdr.Llama2c.Basic.Frame
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords
open ProvableZdr.Llama2c.Musl.Stdio

noncomputable def freadWrites (c : Call) : List Range :=
  [(c.rsp - 256, 256), (Fread.fp c, allocationBytes), (Fread.dst c, (Fread.size c).toNat),
   (Musl.errnoSlotOf c.args c.mem, 4)]

/-- `Covers`, also accepting a write that is literally one of the targets (no bound needed). -/
private def Covers' (W W' : List Range) : Prop :=
  ∀ w ∈ W, w ∈ W' ∨ ∃ w' ∈ W', w'.1.toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ w'.1.toNat + w'.2 ∧
    w'.1.toNat + w'.2 ≤ Memory.userLimit

private theorem Survives.widen' {m m' : KernelData} {W W' : List Range} (h : Survives m m' W) (cov : Covers' W W') :
    Survives m m' W' := by
  have sub {a : BitVec 64} {n : Nat} (hap : ∀ w ∈ W', Apart m a n w.1 w.2) : ∀ w ∈ W, Apart m a n w.1 w.2 := by
    intro w hw
    rcases cov w hw with mem|⟨w', hw', h1, h2, h3⟩
    · exact hap w mem
    · exact (hap w' hw').sub h3 h1 h2
  exact ⟨fun a lo mapped hap => h.mapping a lo mapped (sub hap), fun a lo mapped hap => h.bytes a lo mapped (sub hap)⟩

private theorem Covers'.left {W W' : List Range} : Covers' W (W ++ W') :=
  fun _ hw => .inl (List.mem_append_left _ hw)

private theorem Covers'.append {W₁ W₂ W' : List Range} (h₁ : Covers' W₁ W') (h₂ : Covers' W₂ W') :
    Covers' (W₁ ++ W₂) W' := by
  intro w hw
  rcases List.mem_append.mp hw with h|h
  · exact h₁ w h
  · exact h₂ w h

private theorem Covers'.self {W : List Range} : Covers' W W := fun _ hw => .inl hw

/-- `__stdio_read`'s footprint as a byte-level frame clause. -/
private theorem postSurvives {a : ReadFile.Activation} {o rs} (p : ReadFile.Post a o rs) (r : ReadFile.Ready a) :
    Survives a.caller.mem o.store (ReadFile.footprint a.caller a.buf) ∧ Memory.space o.store = Memory.space a.caller.mem := by
  obtain ⟨sp, ld⟩ := p.memory r
  refine ⟨⟨fun _ _ _ _ => by rw [sp], fun x lo _ hap => ?_⟩, sp⟩
  have e := memByte_of_memLoad_eq (ld x 8 (by change x.toNat + 1 ≤ _; omega) hap) 0 (by decide)
  simpa using e

section
variable {c : Call}

/-- The numeric bounds every covering argument uses. -/
private structure Bounds (c : Call) : Prop where
  sp : 256 ≤ c.rsp.toNat
  top : c.rsp.toNat + 8 ≤ Memory.userLimit
  fp : (Fread.fp c).toNat + allocationBytes ≤ Memory.userLimit
  dst : (Fread.dst c).toNat + (Fread.size c).toNat ≤ Memory.userLimit

/-- Normalize the call's stack pointer and the FILE sizes, then decide numerically. -/
local macro "cov_omega" : tactic =>
  `(tactic| (simp only [Call.rsp, slot, ReadFile.linkSlot, ReadReply.lastByte, ReadRequest.directLength,
      Fin.val_ofNat, Nat.reduceMod, Nat.reduceMul, Fread.childSlot, Fread.flag, Fread.lengthSlot, Fread.callSlot, Fread.fp, Fread.dst, Fread.size, Memory.userLimit, Musl.Stdio.allocationBytes, Musl.Stdio.fileBytes, Musl.Stdio.ungetBytes,
      Musl.Stdio.bufferBytes] at *; bv_omega))

private theorem modeCovers (b : Bounds c) : Covers' (Fread.modeWrites c) (freadWrites c) := by
  have := b.sp; have := b.top; have := b.fp
  intro w hw
  simp only [Fread.modeWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact .inr ⟨_, List.mem_cons_self, by cov_omega⟩
  · exact .inr ⟨_, List.mem_cons_self, by cov_omega⟩
  · exact .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by cov_omega⟩

private theorem linkCovers (b : Bounds c) : Covers' [(Fread.childSlot c, 8)] (freadWrites c) := by
  have := b.sp; have := b.top
  intro w hw
  obtain rfl := List.mem_singleton.mp hw
  exact .inr ⟨_, List.mem_cons_self, by cov_omega⟩

private theorem modeStep {m o} (b : Bounds c) (S : Survives c.mem m (freadWrites c))
    (sp : Memory.space m = Memory.space c.mem) (mode : Fread.ModeResult c m o) :
    Survives c.mem o.store (freadWrites c) ∧ Memory.space o.store = Memory.space c.mem :=
  ⟨(S.trans sp (Survives.ofKeptBytes mode.frame)).widen' (Covers'.self.append (modeCovers b)), mode.frame.space.trans sp⟩

private theorem refillCore {n m} {a : ReadFile.Activation} {out : Fread.Out} (b : Bounds c)
    (hfs : ∀ w ∈ freadWrites c, Apart c.mem (word c.args 53) 8 w.1 w.2)
    (S : Survives c.mem m (freadWrites c))
    (sp : Memory.space m = Memory.space c.mem) (upper : n.toNat ≤ (Fread.size c).toNat)
    (oriented : ∃ o : Fread.Out, Fread.ModeResult c m o ∧ ∃ v, Fread.Loop c v n ∧ Fread.DataChild c n v o.store a.caller)
    (input : ReadRequest.Input a.caller a.buf a.fd) (scratch : ReadFile.Scratch a.caller a.buf)
    (roomAt : n.toNat < (Fread.size c).toNat → Fread.ModeRoom c m ∧ ∃ kind, (kind=.checkpoint ∨ kind=.tokenizer) ∧ FileRep m (Fread.fp c) kind)
    (postFrame : Survives a.caller.mem out.store (ReadFile.footprint a.caller a.buf) ∧ Memory.space out.store = Memory.space a.caller.mem)
    (count : (word out.values 0).toNat ≤ (word a.caller.args 2).toNat) :
    Survives c.mem out.store (freadWrites c) ∧ Memory.space out.store = Memory.space c.mem ∧
      n.toNat < (Fread.size c).toNat ∧ (word out.values 0).toNat ≤ (Fread.size c).toNat - n.toNat := by
  obtain ⟨o, mode, v, regs, child⟩ := oriented
  have pos := input.positive
  rw [child.count] at pos
  have less : n.toNat < (Fread.size c).toNat := by
    have : n ≠ Fread.size c := fun e => pos (by rw [e]; exact BitVec.sub_self _)
    have : n.toNat ≠ (Fread.size c).toNat := fun e => this (BitVec.eq_of_toNat_eq e)
    omega
  obtain ⟨room,kind,which,rep⟩ := roomAt less
  have rep' := (mode.stream room rep).1
  have link : KeptBytes o.store a.caller.mem [(Fread.childSlot c, 8)] := child.memory ▸ KeptBytes.store _ _ _
  have spMode := mode.frame.space.trans sp
  have spInner : Memory.space a.caller.mem = Memory.space c.mem := link.space.trans spMode
  have S1 : Survives c.mem a.caller.mem (freadWrites c) :=
    ((modeStep b S sp mode).1.trans spMode (Survives.ofKeptBytes link)).widen' (Covers'.self.append (linkCovers b))
  -- The buffer is the one after the FILE and its unget area.
  have buf : a.buf = Fread.fp c + BitVec.ofNat 64 (Musl.Stdio.fileBytes + Musl.Stdio.ungetBytes) := by
    have b1 := input.buffer
    rw [child.file, child.memory] at b1
    have b2 : field (memStore o.store (Fread.childSlot c) Fread.dataPC) (Fread.fp c) 88 64 = field o.store (Fread.fp c) 88 64 := by
      unfold field
      apply (KeptBytes.store o.store (Fread.childSlot c) Fread.dataPC).load (room.file.readAt 88 8 (by decide) (by decide)).1
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact Apart.of_space' mode.frame.space (room.file.apartFrame room.linkFile 88 8 (by decide) (by decide)).symm
    rw [← b1, b2, rep'.buf]
    rcases which with rfl|rfl <;> rfl
  -- The errno slot `__stdio_read` computes is the caller's.
  have fs : word a.caller.args 53 = word c.args 53 :=
    congrArg Prod.fst (child.saved.2.2.2.2.2.2.trans regs.ctrl)
  have fsRead := scratch.fs
  rw [fs] at fsRead
  have Kp := ReadRequest.frame a.caller a.buf
  have mappedFs : Mapped c.mem (word c.args 53) 8 := by
    have r := Mapped.of_readable fsRead
    exact ⟨r.1, fun i hi => by rw [← spInner]; exact r.2 i hi⟩
  have csp := child.sp
  have := b.sp; have := b.top; have := b.fp; have := b.dst
  have errno : Musl.errnoSlot (ReadRequest.prepared a.caller a.buf) (word a.caller.args 53) =
      Musl.errnoSlotOf c.args c.mem := by
    have e2 := S1.load (n := 64) mappedFs hfs
    have e1 : memLoad (ReadRequest.prepared a.caller a.buf) (word c.args 53) 64 =
        memLoad a.caller.mem (word c.args 53) 64 := by
      refine Kp.load fsRead.1 ?_
      intro w hw
      simp only [ranges, ReadRequest.spills, List.map, List.mem_cons, List.not_mem_nil, or_false] at hw
      have st := Apart.of_space' spInner (hfs _ List.mem_cons_self)
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact st.sub (by cov_omega) (by cov_omega) (by cov_omega)
    show memLoad _ (word a.caller.args 53) 64 + 0x34 = memLoad c.mem (word c.args 53) 64 + 0x34
    rw [fs, e1, e2]
  obtain ⟨Spost, spPost⟩ := postFrame
  have cd := child.dest; have cc := child.count; have cf := child.file
  have fc : Covers' (ReadFile.footprint a.caller a.buf) (freadWrites c) := by
    intro w hw
    simp only [ReadFile.footprint, ReadFile.userRanges, ReadFile.fillWrites, ReadFile.scratchRanges,
      ReadFile.kernelWrites, errno, ranges, ReadRequest.spills, List.map, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | (refine .inl ?_; simp only [freadWrites, List.mem_cons, List.not_mem_nil, or_false, or_true]; done)
      | (refine .inr ⟨_, List.mem_cons_self, ?_⟩; cov_omega)
      | (refine .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩; cov_omega)
      | (refine .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩; cov_omega)
  refine ⟨(S1.trans spInner Spost).widen' (Covers'.left.append fc), spPost.trans spInner, less, ?_⟩
  rwa [cc, BitVec.toNat_sub_of_le (BitVec.le_def.mpr upper)] at count

private theorem refill {n m prior a out log} (h : Fread.RegularReady c) (b : Bounds c)
    (hfs : ∀ w ∈ freadWrites c, Apart c.mem (word c.args 53) 8 w.1 w.2)
    (past : Fread.History c n m prior) (S : Survives c.mem m (freadWrites c))
    (sp : Memory.space m = Memory.space c.mem) (upper : n.toNat ≤ (Fread.size c).toNat)
    (step : Fread.RefillStep c n m a out log) :
    Survives c.mem out.store (freadWrites c) ∧ Memory.space out.store = Memory.space c.mem ∧
      n.toNat < (Fread.size c).toNat ∧ (word out.values 0).toNat ≤ (Fread.size c).toNat - n.toNat := by
  apply refillCore b hfs S sp upper step.oriented step.ready.input step.ready.scratch
    (fun lt => ⟨(h.iteration n m prior past lt).room,(h.iteration n m prior past lt).regular⟩)
    (postSurvives step.result step.ready)
  rcases step.result.count step.ready with zero|⟨_,_,_,_,_,_,bound⟩
  · rw [zero]; exact Nat.zero_le _
  · exact bound

/-- The buffered prefix writes its frame, two FILE fields and the copied prefix of the destination. -/
private theorem bufferedCovers (b : Bounds c) : Covers' (Fread.regions c Fread.bufferWrites) (freadWrites c) := by
  have := b.sp; have := b.top; have := b.fp; have := b.dst
  have tk : (Fread.takeCount c).toNat ≤ (Fread.size c).toNat := by
    unfold Fread.takeCount; rw [Fread.clipped_length]; exact Nat.min_le_right ..
  intro w hw
  simp only [Fread.regions, Fread.bufferWrites, Fread.initialRegions, Fread.savedRegions, Fread.copyRegions,
    List.map, List.cons_append, List.nil_append, Fread.Region.range, List.mem_cons, List.not_mem_nil, or_false,
    slot, show ((1 : Fin 7) : Nat) = 1 from rfl, show ((2 : Fin 7) : Nat) = 2 from rfl,
    show ((3 : Fin 7) : Nat) = 3 from rfl, show ((4 : Fin 7) : Nat) = 4 from rfl,
    show ((5 : Fin 7) : Nat) = 5 from rfl, show ((6 : Fin 7) : Nat) = 6 from rfl, Fread.lengthSlot, Fread.callSlot,
    show ((8 : Fin 11) : Nat) = 8 from rfl, show ((10 : Fin 11) : Nat) = 10 from rfl] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | (refine .inr ⟨_, List.mem_cons_self, ?_⟩; cov_omega)
    | (refine .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩; cov_omega)
    | (refine .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩; cov_omega)

private theorem history {n m log} (h : Fread.RegularReady c) (b : Bounds c)
    (hfs : ∀ w ∈ freadWrites c, Apart c.mem (word c.args 53) 8 w.1 w.2) (past : Fread.History c n m log) :
    Survives c.mem m (freadWrites c) ∧ Memory.space m = Memory.space c.mem ∧ n.toNat ≤ (Fread.size c).toNat := by
  induction past with
  | start initial =>
    refine ⟨(Survives.ofKeptBytes initial.frame).widen' (bufferedCovers b), initial.frame.space, ?_⟩
    unfold Fread.takeCount; rw [Fread.clipped_length]; exact Nat.min_le_right ..
  | @next n m prior a out log past step positive ih =>
    obtain ⟨S, sp, upper⟩ := ih
    obtain ⟨S', sp', less, bound⟩ := refill h b hfs past S sp upper step
    refine ⟨S', sp', ?_⟩
    have : (word out.values 0).toNat ≠ 0 := fun e => positive (BitVec.eq_of_toNat_eq (by simpa using e))
    have lim := (Fread.size c).isLt
    bv_omega

private theorem timerRefill {n m prior a out log} (h : Fread.Timer.RegularReady c) (b : Bounds c)
    (hfs : ∀ w ∈ freadWrites c, Apart c.mem (word c.args 53) 8 w.1 w.2)
    (past : Fread.Timer.History c n m prior) (S : Survives c.mem m (freadWrites c))
    (sp : Memory.space m = Memory.space c.mem) (upper : n.toNat ≤ (Fread.size c).toNat)
    (step : Fread.Timer.RefillStep c n m a out log) :
    Survives c.mem out.store (freadWrites c) ∧ Memory.space out.store = Memory.space c.mem ∧
      n.toNat < (Fread.size c).toNat ∧ (word out.values 0).toNat ≤ (Fread.size c).toNat - n.toNat := by
  apply refillCore b hfs S sp upper step.oriented step.ready.input step.ready.scratch
    (fun lt => ⟨(h.iteration n m prior past lt).room,(h.iteration n m prior past lt).regular⟩)
  · obtain ⟨view,load⟩ := ReadFile.timerPostMemory step.result step.ready
    refine ⟨⟨fun _ _ _ _ => by rw [view],fun x lo _ apart => ?_⟩,view⟩
    simpa using memByte_of_memLoad_eq (load x 8 (by change x.toNat+1 ≤ _; omega) apart) 0 (by decide)
  · rcases ReadFile.timerPostCount step.result step.ready with zero|⟨_,_,_,_,_,_,bound⟩
    · rw [zero]; exact Nat.zero_le _
    · exact bound

private theorem timerHistory {n m log} (h : Fread.Timer.RegularReady c) (b : Bounds c)
    (hfs : ∀ w ∈ freadWrites c, Apart c.mem (word c.args 53) 8 w.1 w.2) (past : Fread.Timer.History c n m log) :
    Survives c.mem m (freadWrites c) ∧ Memory.space m = Memory.space c.mem ∧ n.toNat ≤ (Fread.size c).toNat := by
  induction past with
  | start initial =>
    refine ⟨(Survives.ofKeptBytes initial.frame).widen' (bufferedCovers b), initial.frame.space, ?_⟩
    unfold Fread.takeCount; rw [Fread.clipped_length]; exact Nat.min_le_right ..
  | @next n m prior a out log past step positive ih =>
    obtain ⟨S, sp, upper⟩ := ih
    obtain ⟨S', sp', less, bound⟩ := timerRefill h b hfs past S sp upper step
    refine ⟨S', sp', ?_⟩
    have : (word out.values 0).toNat ≠ 0 := fun e => positive (BitVec.eq_of_toNat_eq (by simpa using e))
    have lim := (Fread.size c).isLt
    bv_omega

end

/-- The address-space frame at the actual entry of __stdio_read, following
    the completed prefix, toread and the guard push for this callback. -/
theorem fread_callbackFrame {c : Call} {n m log o v d} (h : Fread.RegularReady c)
    (past : Fread.History c n m log) (mode : Fread.ModeResult c m o)
    (child : Fread.DataChild c n v o.store d)
    (stack : 256≤c.rsp.toNat) (file : (Fread.fp c).toNat+allocationBytes≤Memory.userLimit)
    (dest : (Fread.dst c).toNat+(Fread.size c).toNat≤Memory.userLimit)
    (fs : ∀ w∈freadWrites c, Apart c.mem (word c.args 53) 8 w.1 w.2) :
    Survives c.mem d.mem (freadWrites c) := by
  have b : Bounds c := ⟨stack,h.ret.1.1,file,dest⟩
  obtain ⟨frame,view,_⟩ := history h b fs past
  have link : KeptBytes o.store d.mem [(Fread.childSlot c,8)] := child.memory ▸ KeptBytes.store _ _ _
  exact ((modeStep b frame view mode).1.trans (mode.frame.space.trans view) (Survives.ofKeptBytes link)).widen'
    (Covers'.self.append (linkCovers b))

/-- Regular-file `fread` keeps every mapped byte of the caller apart from the 256 bytes below RSP, the
FILE allocation, the destination and the `errno` slot.

* `stack`: RSP has 256 bytes of room below it (numeric only; the writes reach `rsp - 176`).
* `file`, `dest`: the FILE allocation and the destination lie below the user limit, so a write
  numerically inside them is covered.
* `fs`: the FS-base word, which locates `errno`, is apart from these writes, so every
  `__stdio_read` call computes the caller's `errno` slot. -/
theorem fread_frame {c : Call} {o log} (h : Fread.RegularReady c) (post : Fread.regularSpec.post c o log)
    (stack : 256 ≤ c.rsp.toNat) (file : (Fread.fp c).toNat + allocationBytes ≤ Memory.userLimit)
    (dest : (Fread.dst c).toNat + (Fread.size c).toNat ≤ Memory.userLimit)
    (fs : ∀ w ∈ freadWrites c, Apart c.mem (word c.args 53) 8 w.1 w.2) :
    Survives c.mem o.store (freadWrites c) ∧ Memory.space o.store=Memory.space c.mem := by
  have b : Bounds c := ⟨stack, h.ret.1.1, file, dest⟩
  obtain ⟨_, res, _⟩ := post
  cases res with
  | full past _ =>
    obtain ⟨frame,view,_⟩ := history h b fs past; exact ⟨frame,view⟩
  | sticky past _ stop _ =>
    obtain ⟨S, sp, _⟩ := history h b fs past
    obtain ⟨o', mode, _, store⟩ := stop
    rw [store]; exact modeStep b S sp mode
  | stopped past _ step _ store _ =>
    obtain ⟨S, sp, upper⟩ := history h b fs past
    rw [store]; obtain ⟨fr,view,_⟩ := refill h b fs past S sp upper step; exact ⟨fr,view⟩

theorem fread_survives {c : Call} {o log} (h : Fread.RegularReady c) (post : Fread.regularSpec.post c o log)
    (stack : 256 ≤ c.rsp.toNat) (file : (Fread.fp c).toNat + allocationBytes ≤ Memory.userLimit)
    (dest : (Fread.dst c).toNat + (Fread.size c).toNat ≤ Memory.userLimit)
    (fs : ∀ w ∈ freadWrites c, Apart c.mem (word c.args 53) 8 w.1 w.2) :
    Survives c.mem o.store (freadWrites c) :=
  (fread_frame h post stack file dest fs).1

theorem timerFreadSurvives {c : Call} {o log} (h : Fread.Timer.RegularReady c) (post : Fread.Timer.regularSpec.post c o log)
    (stack : 256 ≤ c.rsp.toNat) (file : (Fread.fp c).toNat + allocationBytes ≤ Memory.userLimit)
    (dest : (Fread.dst c).toNat + (Fread.size c).toNat ≤ Memory.userLimit)
    (fs : ∀ w ∈ freadWrites c, Apart c.mem (word c.args 53) 8 w.1 w.2) :
    Survives c.mem o.store (freadWrites c) := by
  have b : Bounds c := ⟨stack, h.ret.1.1, file, dest⟩
  obtain ⟨nominal,_,res,_,elapsed,_⟩ := post
  have space := congrArg (fun s : Option AddressSpace => s.getD {}) elapsed.memory.1
  change Memory.space o.store = Memory.space nominal.store at space
  suffices prior : Survives c.mem nominal.store (freadWrites c) by
    refine ⟨fun p lo mp apart => by rw [space]; exact prior.mapping p lo mp apart,fun p lo mp apart => ?_⟩
    have load := Musl.memLoad_of_memory elapsed.memory.1 elapsed.memory.2.1 p 8
    have byte := memByte_of_memLoad_eq load 0 (by decide)
    exact (by simpa using byte : memByte o.store p=memByte nominal.store p).trans (prior.bytes p lo mp apart)
  cases res with
  | full past _ => exact (timerHistory h b fs past).1
  | sticky past _ stop _ =>
    obtain ⟨S, sp, _⟩ := timerHistory h b fs past
    obtain ⟨o', mode, _, store⟩ := stop
    rw [store]; exact (modeStep b S sp mode).1
  | stopped past _ step _ store _ =>
    obtain ⟨S, sp, upper⟩ := timerHistory h b fs past
    rw [store]; exact (timerRefill h b fs past S sp upper step).1

end ProvableZdr.Llama2c.Basic.Frame
