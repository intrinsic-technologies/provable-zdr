import ProvableZdr.Llama2c.BuildTokenizer.StoreCertificates
import ProvableZdr.Llama2c.BuildTokenizer.FreadNull
import ProvableZdr.Llama2c.BuildTokenizer.NullCopy
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FaultTimers

namespace ProvableZdr.Llama2c.BuildTokenizer.FreadNull
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Musl.Stdio.Fread NullCopy

set_option maxRecDepth 10000

abbrev prefixSize (c : Call) := (takeCount c).toNat
abbrev faultStore (c : Call) := copyMem c (marked c)
def selected (c : Call) := unitFor (prefixSize c)

theorem selectedFits {c : Call} (pos : 0 < prefixSize c) : (selected c).bytes ≤ prefixSize c := by
  unfold selected unitFor
  split <;> simp only [UnitSize.bytes] <;> omega

theorem storePC (k : UnitSize) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    Thread.pc image (atStore k v m s) = some k.pc := by
  cases k <;> rw [Thread.pc_entry _ _ rfl]
  · change image.blockAddr "memcpy" 6 = some 0x40c4c6
    decide +kernel
  · change image.blockAddr "memcpy" 4 = some 0x40c4be
    decide +kernel

/-- The first attempted write is impossible in the current address space.
    For REP the counter is positive, so the zero-count exit is unavailable. -/
theorem storeStuck (k : UnitSize) (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (null : word v 7=0) (hole : (Memory.space m).mappingAt? 0=none)
    (count : k = .quad → 0 < (word v 1).toNat) :
    (atStore k v m s).step image=.stuck := by
  have noWrite {n : Nat} (pos : 0<n) : ¬Writable image.code m (word v 7) n := by
    rw [null]
    intro wr
    obtain ⟨_,found,_⟩ := wr.2.1 0 pos
    change (Memory.space m).mappingAt? 0=some _ at found
    rw [hole] at found
    contradiction
  cases k with
  | byte =>
    have counts : (Fn.memcpy.ir place_memcpy).counts 6 = [3,3,1] := rfl
    rw [Thread.step_inside (F:=Fn.memcpy.ir place_memcpy) func_memcpy (by change 1<3; decide)]
    dsimp only [atStore,NullCopy.block,Cursor.advance]
    simp only [counts,List.getElem_cons_zero,Fn.memcpy.b6,Block.advance,dialect_eval,OpOn.eval_out_kernel]
    erw [exec_movs_kernel (by decide)]
    rw [ite_eq_right (by
      simp (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,Reg.count,
        Nat.reduceAdd,BitVec.reduceEq,cfg_eval]
      exact fun h => noWrite (by decide) h.2.2)]
  | quad =>
    have nz : word v 1≠0 := by intro z; have h:=count rfl; rw [z] at h; contradiction
    rw [Thread.step_last (F:=Fn.memcpy.ir place_memcpy) func_memcpy (by change ¬1<1; decide)]
    change Thread.transfer _ _ _ _ ((Fn.memcpy.b4 place_memcpy).eval (dialect image.code) v m)=_
    rw [Fn.memcpy.b4_eval]
    have guard : ¬ (Value.get 64 v[1]=0 ∨ v[22].get 1=0 ∧ Readable m (word v 6) 8 ∧ Writable image.code m (word v 7) 8) :=
      fun h => h.elim nz (fun q => noWrite (by decide) q.2.2)
    dsimp only
    unfold word at guard
    rw [ite_eq_right guard]
    rfl

/-- The STORE form's operands at the map represented by the linked image. -/
def CopyOperands (k : UnitSize) (u : Thread KernelData) (src count : BitVec 64) : Prop :=
  Represented.WordAt u 6 src ∧ Represented.WordAt u 7 0 ∧
    Readable u.cursor.store src k.bytes ∧ (k=.quad → Represented.WordAt u 1 count ∧ count≠0)

/-- The instruction reads its source before the destination page fault. -/
theorem copyCertificate (k : UnitSize) (src count : Ptr) (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    {tid} (op : CopyOperands k (atStore k v m s) src count)
    (stuck : (atStore k v m s).step image=.stuck) (hole : (Memory.space m).mappingAt? 0=none)
    (cur : m.current=some tid) (process : FaultProcess m tid) (low : VectorNull.LowPages (Memory.space m)) :
    Nonempty (StoreFaultThread instrs.knows image tid (atStore k v m s)) := by
  cases k with
  | byte => exact NullStore.thread (.byteCopy src) (storePC ..) ⟨op.1,op.2.1,op.2.2.1⟩ stuck hole cur process low
  | quad =>
    exact NullStore.thread (.quadCopy src count) (storePC ..) ⟨⟨op.1,op.2.1,op.2.2.1⟩,op.2.2.2 rfl⟩
      stuck hole cur process low

structure BufferedInput (c : Call) : Prop where
  entry : Entry c
  null : dst c = 0
  hasBytes : first c ≠ last c
  source : Readable c.mem (first c) (prefixSize c)
  page : (Memory.space c.mem).mappingAt? 0 = none
  quiet : NoArmedTimer c.mem
  df : c.args[22].get 1 = 0
  process : ∀ tid, c.mem.current=some tid → FaultProcess c.mem tid
  low : VectorNull.LowPages (Memory.space c.mem)

/-- Readable input, register and address-space facts needed by the first
    null copy. No FILE-table restriction is needed for timer delivery. -/
structure BufferedReady (c : Call) : Prop where
  entry : Entry c
  null : dst c = 0
  hasBytes : first c ≠ last c
  source : Readable c.mem (first c) (prefixSize c)
  page : (Memory.space c.mem).mappingAt? 0 = none
  process : ∀ tid, c.mem.current=some tid → FaultProcess c.mem tid
  low : VectorNull.LowPages (Memory.space c.mem)

/-- The exact pre-fault store contains the fread frame writes and FILE
    orientation change. Reaching memcpy's faulting PC added no syscall. -/
noncomputable def bufferedSpec : CallsSpec true where
  faultMap := some instrs.knows
  Ctx := Call
  pre c a m := c.Holds a m ∧ BufferedInput c
  post _ _ _ := False
  fault _ c _ u rs := rs=[] ∧ Thread.pc image u = some (selected c).pc ∧
    u.cursor.store=faultStore c ∧ KeptBytes c.mem u.cursor.store (copyWrites c)

/-- The exact linked prefix and its store-fault certificate after any
    number of timer expiries at the reached MOVS instruction. -/
theorem bufferedPath {c : Call} (h : BufferedReady c) (st : List (Frame KernelData)) :
    ∃ t u, Thread.enterFn image "fread" c.args c.mem st = some t ∧ StepsLe image 48 t u ∧
      u.cursor.store = faultStore c ∧ Thread.pc image u = some (selected c).pc ∧
      ∀ tid, c.mem.current = some tid → ∀ k, TimersExpired (faultStore c) k →
        Nonempty (StoreFaultThread instrs.knows image tid (u.withStore k)) := by
  obtain ⟨t,u,a,start,called,front,null,src,count,positive,df,sw,dw⟩ := buffered h.entry h.null h.hasBytes st
  obtain ⟨u',w,entered,tail_,op,quad⟩ := firstStore a (faultStore c) _ null positive
  obtain rfl := Option.some.inj (called.symm.trans entered)
  have choice : unitFor (word a 2).toNat = selected c := congrArg (fun x : BitVec 64 => unitFor x.toNat) count
  rw [choice] at tail_ quad
  obtain ⟨n,cap,run⟩ := front.trans tail_
  let stack := Frame.call "fread" 4 (some ⟨64,copyPC⟩)::st
  refine ⟨t,atStore (selected c) w (faultStore c) stack,start,⟨n,by omega,run⟩,?_,storePC ..,?_⟩
  · cases selected c <;> rfl
  intro tid cur k expired
  have view : Memory.space k = Memory.space c.mem :=
    (congrArg (·.getD {}) expired.memory.1).trans (copyFrame c).space
  have page : (Memory.space k).mappingAt? 0 = none := view ▸ h.page
  have process := ((h.process tid cur).kept (copyFrame c)).afterTimers expired
  have current : k.current = some tid := by
    rw [expired.memory.2.2.1]
    obtain ⟨_,eq⟩ := (copyFrame c).eq
    change (copyMem c (marked c)).current = some tid
    rw [eq]; exact cur
  have read : Readable k (first c) (selected c).bytes := by
    have within := h.source.sub (Nat.le_refl _) (Nat.add_le_add_left
      (selectedFits (c:=c) (by simpa only [count,prefixSize] using positive)) _)
    exact ⟨within.1,Accessible.of_space' view within.2⟩
  have source := op.src.trans src
  have rsi : w[6]=⟨64,first c⟩ := (Represented.wordValue (op.rsi sw)).trans (congrArg (Value.mk 64) source)
  have rdi : w[7]=⟨64,0⟩ := (Represented.wordValue (op.rdi dw)).trans (congrArg (Value.mk 64) op.dst)
  have actual : CopyOperands (selected c) (atStore (selected c) w k stack) (first c) (word w 1) := by
    cases unit : selected c with
    | byte =>
      rw [unit] at read
      have facts := Represented.movsb (u:=atStore .byte w k stack) rfl rfl rfl
        (by simpa only [Vector.getElem?_eq_getElem (by decide : 6<Reg.count)] using congrArg some rsi)
        (by simpa only [Vector.getElem?_eq_getElem (by decide : 7<Reg.count)] using congrArg some rdi) read page
      exact ⟨Represented.wordAt facts.1.1,Represented.wordAt facts.1.2.1,facts.1.2.2,fun bad => by contradiction⟩
    | quad =>
      rw [unit] at read
      obtain ⟨pos,width⟩ := quad unit
      have nz : word w 1≠0 := by intro z; rw [z] at pos; contradiction
      have rcx : w[1]=⟨64,word w 1⟩ := Represented.wordValue width
      have facts := Represented.repMovsq (u:=atStore .quad w k stack) rfl rfl rfl
        (by simpa only [Vector.getElem?_eq_getElem (by decide : 6<Reg.count)] using congrArg some rsi)
        (by simpa only [Vector.getElem?_eq_getElem (by decide : 7<Reg.count)] using congrArg some rdi)
        (by simpa only [Vector.getElem?_eq_getElem (by decide : 1<Reg.count)] using congrArg some rcx) nz read page
      exact ⟨Represented.wordAt facts.1.1.1,Represented.wordAt facts.1.1.2.1,facts.1.1.2.2,fun _ => ⟨Represented.wordAt (x:=⟨64,word w 1⟩) facts.1.2.1,facts.1.2.2⟩⟩
  have ret := copyCertificate (selected c) (first c) (word w 1) w k stack actual
    (storeStuck _ _ _ _ op.dst page (fun unit => (quad unit).1)) page current process (view ▸ h.low)
  change Nonempty (StoreFaultThread _ _ _ ((atStore (selected c) w (faultStore c) stack).withStore k))
  cases unit : selected c <;> rw [unit] at ret <;> exact ret

/-- On the already-buffered, positive-prefix arm, the whole public fread
    call reaches its certified store within 48 instructions. -/
theorem bufferedBudget (limit : Nat) : CallsBudgetAt image "fread" bufferedSpec limit 48 := by
  rintro c _ _ _ ⟨⟨rfl,rfl⟩,h⟩ st
  change Call at c
  obtain ⟨t,u,en,⟨n,bound,run⟩,store,pc,cert⟩ :=
    bufferedPath (c:=c) ⟨h.entry,h.null,h.hasBytes,h.source,h.page,h.process,h.low⟩ st
  refine ⟨t,en,?_⟩
  intro K L tid cur alone α obs acc
  have stop : CallsSegment L tid obs (CallsEnd (K:=K) image bufferedSpec c st tid obs acc) 0 acc u := by
    apply CallReturn.afterExpiries
    intro k expired
    have histories : TimersExpired (faultStore c) k := store ▸ expired
    have eq := CallReturn.expiry_eq (show NoArmedTimer (faultStore c) by
      obtain ⟨_,eq⟩ := (copyFrame c).eq
      change NoArmedTimer (copyMem c (marked c))
      rw [eq]; exact h.quiet) histories
    have same := Thread.withStore_eq_self (t:=u) (store.trans eq.symm)
    obtain ⟨at_⟩ := cert tid cur k histories
    rw [same] at at_ ⊢
    exact CallsEnd.of_representedStoreFault rfl at_ (rs:=[]) ⟨rfl,pc,store,store ▸ copyFrame c⟩
      (by simp [callsObserved])
  exact (CallsInvariant.steps (fun loc => loc.enterFn en) run stop).mono (by omega)

theorem bufferedContract : SatisfiesCalls image "fread" bufferedSpec := fun lim => ⟨48,bufferedBudget lim⟩

end ProvableZdr.Llama2c.BuildTokenizer.FreadNull
