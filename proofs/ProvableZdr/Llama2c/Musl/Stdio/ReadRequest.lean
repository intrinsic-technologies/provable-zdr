import ProvableZdr.Llama2c.Img.Evals426
import ProvableZdr.Llama2c.Img.Evals427
import ProvableZdr.Llama2c.Img.Evals428
import ProvableZdr.Llama2c.Musl.Fn.StackWords
import ProvableZdr.Llama2c.Musl.Stdio.FileAccess
import ProvableZdr.Llama2c.Musl.Stdio.Input
import LinuxUserProofs.VM.PendingCall
namespace ProvableZdr.Llama2c.Musl.Stdio.ReadRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

set_option maxRecDepth 8192 in
private theorem lookup : image.func "__stdio_read" = some (Fn.__stdio_read.ir place___stdio_read) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__stdio_read.fn, place___stdio_read⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__stdio_read")) rfl

private noncomputable abbrev block (b : Nat) (f : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData)) : Thread KernelData := ⟨"__stdio_read",b,0,⟨v,f place___stdio_read,m⟩,s⟩

abbrev Slot := Fin 8
def spills (c : Call) (buf : Ptr) : List (Slot × Ptr) :=
  [(1,word c.args 12),(2,word c.args 5),(3,word c.args 3),(7,word c.args 6),
   (4,1024),(5,buf),(6,word c.args 2-1)]
def prepared (c : Call) (buf : Ptr) := save c (spills c buf) c.mem

structure Input (c : Call) (buf : Ptr) (fd : BitVec 32) : Prop where
  room : Room 7 c
  file : FileAccess c.mem (word c.args 7)
  separate : ∀ i : Slot, Apart c.mem (slot c i) 8 (word c.args 7) 232
  size : field c.mem (word c.args 7) 96 64 = 1024
  buffer : field c.mem (word c.args 7) 88 64 = buf
  descriptor : field c.mem (word c.args 7) 120 32 = fd
  allowed : fd = 0 ∨ fd = 3 ∨ fd = 4
  positive : word c.args 2 ≠ 0

theorem Input.of_file {c : Call} {kind : FileKind} (file : FileRep c.mem (word c.args 7) kind)
    (access : FileAccess c.mem (word c.args 7)) (room : Room 7 c)
    (sep : ∀ i : Slot, Apart c.mem (slot c i) 8 (word c.args 7) 232)
    (readKind : kind = .stdin ∨ kind = .checkpoint ∨ kind = .tokenizer) (pos : word c.args 2 ≠ 0) :
    Input c (kind.buffer (word c.args 7)) (BitVec.ofNat 32 kind.fd) := by
  refine ⟨room,access,sep,?_,file.buf,file.descriptor,?_,pos⟩
  · rcases readKind with rfl|rfl|rfl <;> exact file.size
  · rcases readKind with rfl|rfl|rfl <;> decide

/-- The kernel's two iovecs. Each field is an actual little-endian word in
the final stack store, and the second range is musl's 1024-byte buffer. -/
theorem iovecs {c buf fd} (h : Input c buf fd) :
    let m := prepared c buf
    memLoad m (c.rsp-56) 64 = word c.args 6 ∧ memLoad m (c.rsp-48) 64 = word c.args 2-1 ∧
    memLoad m (c.rsp-40) 64 = buf ∧ memLoad m (c.rsp-32) 64 = 1024 := by
  have ok : ∀ x ∈ spills c buf, x.1 ≠ 0 := by
    intro x hx
    simp only [spills, List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> decide
  have load (i : Slot) := save_load c h.room i (spills c buf) c.mem rfl ok
  exact ⟨load 7,load 6,load 5,load 4⟩

theorem frame (c : Call) (buf : Ptr) : KeptBytes c.mem (prepared c buf) (ranges c (spills c buf)) :=
  save_kept c (spills c buf) c.mem

structure State (c : Call) (buf : Ptr) (fd : BitVec 32) (u : Regs) : Prop where
  first : word u 0 = word c.args 2-1
  fdarg : word u 7 = fd.signExtend 64
  buffer : word u 6 = buf
  capacity : word u 2 = 1024
  stack : word u 4 = c.rsp-56
  file : word u 3 = word c.args 7
  count : word u 5 = word c.args 2
  destination : word u 12 = word c.args 6
  r13 : u[13] = c.args[13]
  r14 : u[14] = c.args[14]
  r15 : u[15] = c.args[15]
  controls : savedControls u = savedControls c.args
  direction : u[22] = c.args[22]

private theorem stackOffsets (p : Ptr) : p-56+24 = p-32 ∧ p-56+16 = p-40 ∧ p-56+8 = p-48 :=
  ⟨by bv_omega, by bv_omega, by bv_omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 650000 in
private theorem arrange (c : Call) (buf : Ptr) (fd : BitVec 32) (s : List (Frame KernelData)) (h : Input c buf fd) :
    ∃ u, StepsLe image 19 (block 0 Fn.__stdio_read.b0 c.args c.mem s)
      (if word c.args 2-1 = 0 then block 9 Fn.__stdio_read.b9 u (prepared c buf) s
       else block 2 Fn.__stdio_read.b2 u (prepared c buf) s) ∧ State c buf fd u := by
  have fieldKept (k off n : Nat) (bound : off+n/8 ≤ 232) (nz : 0 < n/8) :
      memLoad (save c ((spills c buf).take k) c.mem) (word c.args 7 + BitVec.ofNat 64 off) n =
        field c.mem (word c.args 7) off n := by
    apply (save_kept c ((spills c buf).take k) c.mem).load (h.file.readAt off (n/8) bound nz).1
    intro r hr
    obtain ⟨pair, _, rfl⟩ := List.mem_map.mp hr
    exact (h.file.apartFrame (h.separate pair.1) off (n/8) bound nz).symm
  have cap := (fieldKept 3 96 64 (by decide) (by decide)).trans h.size
  have src := (fieldKept 4 88 64 (by decide) (by decide)).trans h.buffer
  have num := (fieldKept 5 120 32 (by decide) (by decide)).trans h.descriptor
  have wr (i : Slot) (pos : i ≠ 0) := h.room.write i pos
  have rw1 := wr 1 (by decide)
  have rw2 := wr 2 (by decide)
  have rw3 := wr 3 (by decide)
  have rw7 := wr 7 (by decide)
  have rw4 := wr 4 (by decide)
  have rw5 := wr 5 (by decide)
  have rw6 := wr 6 (by decide)
  have rbuf := h.file.readAt 88 8 (by decide) (by decide)
  have rlen := h.file.readAt 96 8 (by decide) (by decide)
  have rfd := h.file.readAt 120 4 (by decide) (by decide)
  let m₁ := memStore c.mem (Value.get 64 c.args[4]-8) (Value.get 64 c.args[12])
  let m₂ := memStore m₁ (Value.get 64 c.args[4]-16) (Value.get 64 c.args[5])
  let m₃ := memStore m₂ (Value.get 64 c.args[4]-24) (Value.get 64 c.args[3])
  let m₄ := memStore m₃ (Value.get 64 c.args[4]-56) (Value.get 64 c.args[6])
  let m₅ := memStore m₄ (c.rsp-32) (1024 : Ptr)
  change memLoad m₃ (Value.get 64 c.args[7]+96) 64 = 1024 at cap
  change memLoad m₄ (Value.get 64 c.args[7]+88) 64 = buf at src
  change memLoad m₅ (Value.get 64 c.args[7]+120) 32 = fd at num
  have first : ∃ u, (block 0 Fn.__stdio_read.b0 c.args c.mem s).blockStep image =
      .next (block 1 Fn.__stdio_read.b1 u m₄ s) ∧
      word u 0 = word c.args 2 ∧ word u 2 = 1024 ∧ word u 7 = word c.args 7 ∧
      word u 4 = c.rsp-56 ∧ word u 3 = word c.args 7 ∧ word u 5 = word c.args 2 ∧
      word u 12 = word c.args 6 ∧ u[13] = c.args[13] ∧ u[14] = c.args[14] ∧
      u[15] = c.args[15] ∧ savedControls u = savedControls c.args ∧ u[22] = c.args[22] := by
    rw [Thread.blockStep_enter lookup,Fn.__stdio_read.b0_eval]
    dsimp only
    simp only [image_code,writable_memStore_iff,readable_memStore_iff]
    erw [ite_eq_left rw1,ite_eq_left rw2,ite_eq_left rw3,ite_eq_left rlen,ite_eq_left rw7]
    dsimp only [m₁,m₂,m₃] at cap
    rw [cap]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__stdio_read.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨v,one,ax,dx,di,sp,bx,bp,r12,r13,r14,r15,ctrl,df⟩ := first
  have before := StepsLe.blockAt lookup one (by decide : max 1 (Fn.__stdio_read.counts 0).length ≤ 10)
  have second : ∃ w, (block 1 Fn.__stdio_read.b1 v m₄ s).blockStep image = .next
      (if word c.args 2-1 = 0 then block 9 Fn.__stdio_read.b9 w (prepared c buf) s
       else block 2 Fn.__stdio_read.b2 w (prepared c buf) s) ∧ State c buf fd w := by
    by_cases z : word c.args 2-1 = 0
    all_goals
      simp only [z, ↓reduceIte]
      unfold word at z
      rw [Thread.blockStep_enter lookup,Fn.__stdio_read.b1_eval]
      unfold word at ax dx di sp
      dsimp only
      rw [ax,dx,di,sp]
      have s32 := stackOffsets c.rsp |>.1
      have s40 := stackOffsets c.rsp |>.2.1
      have s48 := stackOffsets c.rsp |>.2.2
      simp only [image_code,writable_memStore_iff,readable_memStore_iff,s32,s40,s48,m₄,m₃,m₂,m₁]
      erw [ite_eq_left rbuf, ite_eq_left rw4, ite_eq_left rfd, ite_eq_left rw5, ite_eq_left rw6]
      dsimp only [m₁,m₂,m₃,m₄,m₅] at src num
      simp only [src,num]
      have cf : (cmpSpec (1024 : BitVec 64) 1).CF.toNat = 0 := by decide
      simp only [cf, BitVec.add_zero, BitVec.and_self, testFlags, Option.getD_some, beq_iff_eq,word]
      first | rw [ite_eq_left z] | rw [ite_eq_right z]
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__stdio_read.ir,
        Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      refine ⟨?_,?moved,?_⟩
      case moved => rfl
      exact ⟨rfl,rfl,rfl,dx,sp,bx,bp,r12,r13,r14,r15,ctrl,df⟩
  obtain ⟨w,step,st⟩ := second
  exact ⟨w,before.trans (StepsLe.blockAt lookup step (by decide : max 1 (Fn.__stdio_read.counts 1).length ≤ 9)),st⟩

/-- Exact ABI operands and continuation of the syscall selected by the callback. -/
structure Request (c : Call) (buf : Ptr) (fd : BitVec 32) (scalar : Prop) [Decidable scalar] (regs : Regs) : Prop where
  nr : callNumber regs = if scalar then 0 else 19
  descriptor : (callArguments regs).arg1 = fd.signExtend 64
  base : (callArguments regs).arg2 = if scalar then buf else c.rsp-56
  length : (callArguments regs).arg3 = if scalar then 1024 else 2
  allowed : Spec.Llama2c.ttyArgsOk (callNumber regs).toNat (callArguments regs) = true
  sp : word regs 4 = c.rsp-56
  file : word regs 3 = word c.args 7
  count : word regs 5 = word c.args 2
  destination : word regs 12 = word c.args 6
  r13 : regs[13] = c.args[13]
  r14 : regs[14] = c.args[14]
  r15 : regs[15] = c.args[15]
  controls : savedControls regs = savedControls c.args
  direction : regs[22] = c.args[22]

private theorem argsOk {c buf fd scalar} [Decidable scalar] (v : Regs) (h : Input c buf fd)
    (nr : callNumber v = if scalar then 0 else 19) (f : (callArguments v).arg1 = fd.signExtend 64)
    (n : (callArguments v).arg3 = if scalar then 1024 else 2) :
    Spec.Llama2c.ttyArgsOk (callNumber v).toNat (callArguments v) = true := by
  have allowed : Spec.Llama2c.fdIn (fd.signExtend 64) [0,3,4] = true := by
    rcases h.allowed with h|h|h <;> rw [h] <;> decide
  by_cases s : scalar
  · rw [nr,ite_eq_left s]
    change Spec.Llama2c.fdIn (callArguments v).arg1 [0,3,4] = true
    rwa [f]
  · rw [nr,ite_eq_right s]
    change (Spec.Llama2c.fdIn (callArguments v).arg1 [0,3,4] && ((callArguments v).arg3 == 2)) = true
    rw [f,n,ite_eq_right s,allowed]; decide

noncomputable abbrev atSite (scalar : Bool) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :=
  if scalar then block 9 Fn.__stdio_read.b9 v m s else block 3 Fn.__stdio_read.b3 v m s

theorem requestAtAnyStore (c : Call) (buf : Ptr) (fd : BitVec 32) (s : List (Frame KernelData)) (h : Input c buf fd) :
    ∃ t u regs, Thread.enterFn image "__stdio_read" c.args c.mem s = some t ∧ StepsLe image 22 t (atSite (decide (word c.args 2 = 1)) u (prepared c buf) s) ∧
      (∀ k, (atSite (decide (word c.args 2 = 1)) u k s).blockStep image = .kernel regs k
        (if word c.args 2 = 1 then .block "__stdio_read" 9 10 s else .block "__stdio_read" 3 4 s)) ∧
      Request c buf fd (word c.args 2 = 1) regs := by
  obtain ⟨v,a,st⟩ := arrange c buf fd s h
  have entered : Thread.enterFn image "__stdio_read" c.args c.mem s = some (block 0 Fn.__stdio_read.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  by_cases one : word c.args 2 = 1
  · have first : word c.args 2-1 = 0 := by rw [one]; decide
    rw [ite_eq_left first] at a
    simp only [decide_eq_true one,atSite,ite_true]
    refine ⟨_,_,?_,entered,a.mono (by decide),?sys,?_⟩
    case sys =>
      intro k
      rw [ite_eq_left one, Thread.blockStep_enter lookup, Fn.__stdio_read.b9_eval,Thread.transfer_call_sys]
    have num : word v 0 &&& 0xffffffff = 0 := by rw [st.first, first]; decide
    have nr : callNumber v = (if word c.args 2 = 1 then 0 else 19) := by rw [ite_eq_left one]; exact num
    have len : (callArguments v).arg3 = (if word c.args 2 = 1 then 1024 else 2) := by rw [ite_eq_left one]; exact st.capacity
    exact ⟨nr,st.fdarg, by rw [ite_eq_left one]; exact st.buffer,len,
      argsOk v h nr st.fdarg len, st.stack,st.file,st.count,st.destination,st.r13,st.r14,st.r15,st.controls,st.direction⟩
  · have first : word c.args 2-1 ≠ 0 := by bv_omega
    rw [ite_eq_right first] at a
    simp only [decide_eq_false one,atSite,Bool.false_eq_true,ite_false]
    have prep : ∃ w, (block 2 Fn.__stdio_read.b2 v (prepared c buf) s).blockStep image =
        .next (block 3 Fn.__stdio_read.b3 w (prepared c buf) s) ∧
        Request c buf fd (word c.args 2 = 1) w := by
      rw [Thread.blockStep_enter lookup,Fn.__stdio_read.b2_eval]
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__stdio_read.ir,
        Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      refine ⟨_,rfl,?_⟩
      refine ⟨by rw [ite_eq_right one]; change (19 : BitVec 64) &&& 0xffffffff = 19; decide, st.fdarg, by rw [ite_eq_right one]; exact st.stack,
        by rw [ite_eq_right one]; rfl, ?_, st.stack,st.file,st.count,st.destination,st.r13,st.r14,st.r15,st.controls,st.direction⟩
      apply argsOk _ h (scalar := word c.args 2 = 1)
      · rw [ite_eq_right one]; change (19 : BitVec 64) &&& 0xffffffff = 19; decide
      · exact st.fdarg
      · rw [ite_eq_right one]; rfl
    obtain ⟨w,step,params⟩ := prep
    refine ⟨_,_,?_,entered,a.trans
      (StepsLe.blockAt lookup step (by decide : max 1 (Fn.__stdio_read.counts 2).length ≤ 3)), ?sys, ?_⟩
    case sys =>
      intro k
      rw [ite_eq_right one,Thread.blockStep_enter lookup,Fn.__stdio_read.b3_eval,Thread.transfer_call_sys]
    exact ⟨params.nr,params.descriptor,params.base,params.length,params.allowed,params.sp,params.file,params.count,
      params.destination,params.r13,params.r14,params.r15,params.controls,params.direction⟩

theorem requestAt (c : Call) (buf : Ptr) (fd : BitVec 32) (s : List (Frame KernelData)) (h : Input c buf fd) :
    ∃ t u regs, Thread.enterFn image "__stdio_read" c.args c.mem s = some t ∧ StepsLe image 22 t (atSite (decide (word c.args 2 = 1)) u (prepared c buf) s) ∧
      (atSite (decide (word c.args 2 = 1)) u (prepared c buf) s).blockStep image = .kernel regs (prepared c buf)
        (if word c.args 2 = 1 then .block "__stdio_read" 9 10 s else .block "__stdio_read" 3 4 s) ∧
      Request c buf fd (word c.args 2 = 1) regs := by
  obtain ⟨t, u, regs, enter, path, sys, req⟩ := requestAtAnyStore c buf fd s h
  exact ⟨t, u, regs, enter, path, sys _, req⟩

theorem request (c : Call) (buf : Ptr) (fd : BitVec 32) (s : List (Frame KernelData)) (h : Input c buf fd) :
    ∃ t u regs, Thread.enterFn image "__stdio_read" c.args c.mem s = some t ∧ StepsLe image 22 t u ∧
      u.blockStep image = .kernel regs (prepared c buf)
        (if word c.args 2 = 1 then .block "__stdio_read" 9 10 s else .block "__stdio_read" 3 4 s) ∧
      Request c buf fd (word c.args 2 = 1) regs := by
  obtain ⟨t,u,regs,enter,path,sys,req⟩ := requestAt c buf fd s h
  exact ⟨t,_,regs,enter,path,sys,req⟩

/-- Preparing the stack iovecs leaves the canonical input available in every
pre-EOF phase, including an empty read of the marker. -/
theorem stdin_available {s owns files phase} {c : Call} (h : StdioInv s owns files phase c.mem)
    (live : phase ≠ .eof) (buf : Ptr) :
    ∃ tty bytes, (prepared c buf).tty? s.pty = some tty ∧ tty.availableInput? = some bytes ∧
      (bytes = [] ↔ phase = .marker) := by
  obtain ⟨backing, eq⟩ := (frame c buf).1
  obtain ⟨tty,bytes,found,available,marker⟩ := InputPhase.available h live
  rw [eq]
  exact ⟨tty,bytes,found,available,marker⟩

end ProvableZdr.Llama2c.Musl.Stdio.ReadRequest
