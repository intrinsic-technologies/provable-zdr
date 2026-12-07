import ProvableZdr.Llama2c.BuildTokenizer.EncodeSort
import ProvableZdr.Llama2c.BuildTokenizer.StoreCertificates
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.encode
set_option maxRecDepth 16000

private theorem placed : Img.image.entry "encode"=some ⟨fn,Img.place_encode⟩ :=
  Image.ofList_entry (code:=Img.code) Img.namesNodup (e:=⟨fn,Img.place_encode⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="encode")) rfl

private noncomputable def encodeMap (b i : Nat) :=
  (((Img.instrs.fn "encode" ⟨fn,Img.place_encode⟩ placed).instrs b).drop i).2.map

private theorem known {u : Thread KernelData} {b i r} {x : Value}
    (name : u.fn="encode") (label : u.label=b) (index : u.index=i) (member : (r,r)∈encodeMap b i)
    (scope : u.cursor.scope[r]?=some x) : Thread.RegIs Img.instrs.knows u r x := by
  obtain ⟨f,a,j,c,s⟩ := u
  change f="encode" at name
  change a=b at label
  change j=i at index
  subst f; subst a; subst j
  refine ⟨r,?_,scope⟩
  rw [Img.instrs.knows_of (show Img.image.entry _=some ⟨fn,Img.place_encode⟩ from placed)]
  exact member

structure FaultAt (pc : BitVec 64) (reg : Nat) (u : Thread KernelData) : Prop where
  pcAt : Thread.pc Img.image u=some pc
  base : Represented.WordAt u reg 0
  stuck : u.step Img.image=.stuck
  page : (Memory.space u.cursor.store).mappingAt? 0=none

private theorem denied {m : KernelData} {p : BitVec 64} {n : Nat} (hole : (Memory.space m).mappingAt? 0=none)
    (first : p.toNat<4096) (positive : 0<n) : ¬Writable Img.image.code m p n := by
  intro yes
  obtain ⟨_,hit,_⟩ := yes.2.1 0 positive
  have same : (Memory.space m).mappingAt? (p.toNat+0)=(Memory.space m).mappingAt? 0 := by
    change (Memory.space m).mapping? ((p.toNat+0)/4096)=(Memory.space m).mapping? 0
    rw [Nat.add_zero,Nat.div_eq_of_lt first]
  rw [same,hole] at hit; contradiction

/-- The ID store at 0x404a04 follows the indexed vocabulary load. At the
    first iteration that load reads vocab[0]. The reached store equals the input store. -/
theorem sortedFaultWithStore (v : Regs) (m : KernelData) (s : Frames) (zero : word v 2=0)
    (source : Readable m (word v 6+(word v 0 <<< 3)) 8) :
    ∃ u, StepsN Img.image 1 (block 48 b48 v m s) u ∧ u.cursor.store=m ∧ u.stack=s ∧
      ∀ k : KernelData, (Memory.space k).mappingAt? 0=none → FaultAt 0x404a04 2 (u.withStore k) := by
  have steps : (ir Img.place_encode).counts 48=[2,1,2,2,1,2,1] := rfl
  refine ⟨?_,.succ ?s1 (.zero _),?mem,?stack,?_⟩
  case s1 =>
    rw [Thread.step_inside (F:=ir Img.place_encode) encodeFn (by change 1<7; decide)]
    dsimp only [block,Cursor.advance]
    simp only [steps,List.getElem_cons_zero,b48,Block.advance,dialect_eval,OpOn.eval_out_kernel]
    erw [exec_load_kernel (by intro t; rfl)]
    rw [ite_eq_left (by
      simp (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,Reg.count,Nat.reduceAdd,BitVec.reduceEq,
        cfg_eval,BitVec.reduceSetWidth,↓reduceIte]
      exact source)]
  case mem => rfl
  case stack => rfl
  intro k hole
  refine ⟨?pc,?base,?stuck,hole⟩
  case pc =>
    change (Img.image.entry "encode").map _=_
    rw [placed]
    change some (Img.place_encode.pc code 226)=_; rfl
  case base =>
    rw [←zero]
    apply Represented.wordAt (x:=v[2])
    apply known (b:=48) (i:=1) rfl rfl rfl (by decide +kernel)
    exact (show ∀ x y : Value, ((v.push x).push y)[2]? = some v[2] from by
      intro x y
      rw [Vector.getElem?_push,ite_eq_right (by decide),Vector.getElem?_push,ite_eq_right (by decide)]
      exact Vector.getElem?_eq_getElem (by decide)) _ _
  case stuck =>
    have no : ¬Writable Img.image.code k (word v 2+8) 4 := by
      rw [zero]; exact denied hole (by decide) (by decide)
    rw [Thread.step_inside (F:=ir Img.place_encode) encodeFn (by change 2<7; decide)]
    simp only [steps,List.getElem_cons_succ,List.getElem_cons_zero,Thread.withStore,Cursor.advance,Block.advance,dialect_eval]
    erw [movM32R32LowEffect_exec_kernel _ _ _ rfl]
    rw [ite_eq_right (by
      simp (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,Reg.count,Nat.reduceAdd,BitVec.reduceEq,
        cfg_eval,BitVec.reduceSignExtend,BitVec.reduceSetWidth,↓reduceIte]
      exact no)]

theorem sortedFault (v : Regs) (m : KernelData) (s : Frames) (zero : word v 2=0)
    (source : Readable m (word v 6+(word v 0 <<< 3)) 8) (page : (Memory.space m).mappingAt? 0=none) :
    ∃ u, StepsN Img.image 1 (block 48 b48 v m s) u ∧ u.cursor.store=m ∧ u.stack=s ∧ FaultAt 0x404a04 2 u := by
  obtain ⟨u,path,mem,stack,stable⟩ := sortedFaultWithStore v m s zero source
  exact ⟨u,path,mem,stack,by simpa only [Thread.withStore_eq_self (t:=u) rfl] using stable u.cursor.store (mem ▸ page)⟩

/-- Upstream: generalized StoreFaultSite, .movEdxDisp8 RDX with RDX = 0.
    The failing four-byte destination starts at virtual address 8. -/
def SortedCertificate (K : Knows) (tid : Tid) (u : Thread KernelData) : Prop :=
  FaultAt 0x404a04 2 u → CallsTaskEntry u.cursor.store tid → Nonempty (StoreFaultThread K Img.image tid u)

theorem sortedCertificate {tid u} (at_ : FaultAt 0x404a04 2 u)
    (entry : CallsTaskEntry u.cursor.store tid) (process : FaultProcess u.cursor.store tid)
    (low : VectorNull.LowPages (Memory.space u.cursor.store)) :
    Nonempty (StoreFaultThread Img.instrs.knows Img.image tid u) :=
  NullStore.thread .sorted at_.pcAt at_.base at_.stuck at_.page entry.current process low


/-- The BOS block stores the count of one before the first write to a null
    token array. The failed store leaves exactly that count write visible. -/
theorem bosFaultWithStore (v : Regs) (m : KernelData) (s : Frames) (zero : word v 5=0)
    (count : Writable Img.image.code m (word v 14) 4) :
    let k := memStore m (word v 14) (1:BitVec 32)
    ∃ u, StepsN Img.image 1 (block 22 b22 v m s) u ∧ u.cursor.store=k ∧ u.stack=s ∧
      ∀ k : KernelData, (Memory.space k).mappingAt? 0=none → FaultAt 0x404817 5 (u.withStore k) := by
  dsimp only
  have steps : (ir Img.place_encode).counts 22=[1,1,2,1] := rfl
  refine ⟨?_,.succ ?s1 (.zero _),?mem,?stack,?_⟩
  case s1 =>
    rw [Thread.step_inside (F:=ir Img.place_encode) encodeFn (by change 1<4; decide)]
    dsimp only [block,Cursor.advance]
    simp only [steps,List.getElem_cons_zero,b22,Block.advance,dialect_eval,movM32Imm32Effect]
    erw [exec_storeEffect_kernel (n:=32)]
    rw [ite_eq_left (by
      simp (disch := decide) only [Fin.getElem_fin,Reg.count,BitVec.reduceEq,
        cfg_eval,BitVec.reduceSetWidth,↓reduceIte]
      exact count)]
  case stack => rfl
  case mem =>
    simp (disch := decide) only [Fin.getElem_fin,Reg.count,BitVec.reduceEq,
        cfg_eval,BitVec.reduceSetWidth,↓reduceIte]
    rfl
  intro k hole
  refine ⟨?pc,?base,?stuck,hole⟩
  case pc =>
    change (Img.image.entry "encode").map _=_
    rw [placed]
    change some (Img.place_encode.pc code 111)=_; rfl
  case base =>
    rw [←zero]
    apply Represented.wordAt (x:=v[5])
    apply known (b:=22) (i:=1) rfl rfl rfl (by decide +kernel)
    exact (show ∀ x : Value, (v.push x)[5]? = some v[5] from by
      intro x
      rw [Vector.getElem?_push,ite_eq_right (by decide)]
      exact Vector.getElem?_eq_getElem (by decide)) _
  case stuck =>
    have no : ¬Writable Img.image.code k (word v 5) 4 := by
      rw [zero]; exact denied hole (by decide) (by decide)
    rw [Thread.step_inside (F:=ir Img.place_encode) encodeFn (by change 2<4; decide)]
    simp only [steps,List.getElem_cons_succ,List.getElem_cons_zero,Thread.withStore,Cursor.advance,Block.advance,dialect_eval]
    erw [exec_storeEffect_kernel (n:=32)]
    rw [ite_eq_right (by
      simp (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,Reg.count,Nat.reduceAdd,BitVec.reduceEq,
        cfg_eval,BitVec.reduceSignExtend,BitVec.reduceSetWidth,↓reduceIte]
      rw [BitVec.add_zero]; exact no)]

theorem bosFault (v : Regs) (m : KernelData) (s : Frames) (zero : word v 5=0)
    (count : Writable Img.image.code m (word v 14) 4) (page : (Memory.space m).mappingAt? 0=none) :
    let k := memStore m (word v 14) (1:BitVec 32)
    ∃ u, StepsN Img.image 1 (block 22 b22 v m s) u ∧ u.cursor.store=k ∧ u.stack=s ∧ FaultAt 0x404817 5 u := by
  obtain ⟨u,path,mem,stack,stable⟩ := bosFaultWithStore v m s zero count
  have hole := (KeptBytes.store m (word v 14) (1:BitVec 32)).space
  exact ⟨u,path,mem,stack,by simpa only [Thread.withStore_eq_self (t:=u) rfl] using stable u.cursor.store (mem ▸ hole ▸ page)⟩

/-- Upstream: generalized StoreFaultSite, .movImmRbp RBP with RBP = 0.
    The four-byte store follows the successful write to the caller's count. -/
def BosCertificate (K : Knows) (tid : Tid) (u : Thread KernelData) : Prop :=
  FaultAt 0x404817 5 u → CallsTaskEntry u.cursor.store tid → Nonempty (StoreFaultThread K Img.image tid u)

theorem bosCertificate {tid u} (at_ : FaultAt 0x404817 5 u)
    (entry : CallsTaskEntry u.cursor.store tid) (process : FaultProcess u.cursor.store tid)
    (low : VectorNull.LowPages (Memory.space u.cursor.store)) :
    Nonempty (StoreFaultThread Img.instrs.knows Img.image tid u) :=
  NullStore.thread .bos at_.pcAt at_.base at_.stuck at_.page entry.current process low

/-- Block 35 starts by storing AL through RDX. In the first chat iteration
    AL holds the first prompt byte. -/
theorem scratchFault (v : Regs) (m : KernelData) (s : Frames) (zero : word v 2=0)
    (page : (Memory.space m).mappingAt? 0=none) : FaultAt 0x4048fe 2 (block 35 b35 v m s) := by
  have no : ¬Writable Img.image.code m (word v 2) 1 := by
    rw [zero]
    exact denied page (by decide) (by decide)
  refine ⟨?_,?_,?_,page⟩
  · change (Img.image.entry "encode").map _=_
    rw [placed]
    change some (Img.place_encode.pc code 162)=_; rfl
  · rw [←zero]
    apply Represented.wordAt (x:=v[2])
    apply known (b:=35) (i:=0) rfl rfl rfl (by decide +kernel)
    simp only [block,Vector.getElem?_eq_getElem (by decide : 2<Reg.count)]
  · rw [Thread.step_inside (F:=ir Img.place_encode) encodeFn (by change 1<7; decide)]
    dsimp only [block,Cursor.advance]
    simp only [show (ir Img.place_encode).counts 35=[1,2,1,2,2,2,1] by rfl,List.getElem_cons_zero,b35,Block.advance,dialect_eval]
    erw [movM8R8Effect_exec_kernel]
    rw [ite_eq_right (by
      simp (disch := decide) only [Fin.getElem_fin,Reg.count,BitVec.reduceEq,
        cfg_eval,BitVec.reduceSetWidth,↓reduceIte]
      exact no)]

theorem scratchCertificate {tid u} (at_ : FaultAt 0x4048fe 2 u)
    (entry : CallsTaskEntry u.cursor.store tid) (process : FaultProcess u.cursor.store tid)
    (low : VectorNull.LowPages (Memory.space u.cursor.store)) :
    Nonempty (StoreFaultThread Img.instrs.knows Img.image tid u) :=
  NullStore.thread .scratch at_.pcAt at_.base at_.stuck at_.page entry.current process low


/-- A fault consumes no syscall reply. All memory changes before the
    fault are kept in the endpoint for the surrounding encode activation. -/
def FaultEnd (tid : Tid) (pc : BitVec 64) (reg : Nat) (s : Frames) (mem : KernelData)
    (u : Thread KernelData) (K : Knows := Img.instrs.knows) : Prop :=
  FaultAt pc reg u ∧ u.cursor.store=mem ∧ u.stack=s ∧ Nonempty (StoreFaultThread K Img.image tid u)

private theorem faultSegment {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) {b body v m s pc reg n u mem}
    (located : (ir Img.place_encode).blocks b=some (body Img.place_encode))
    (path : StepsN Img.image n (block b body v m s) u) (end_ : FaultEnd tid pc reg s mem u)
    (quiet : NoArmedTimer mem) :
    CallsSegment L tid obs (fun a t => a=base ∧ FaultEnd tid pc reg s mem t) n base (block b body v m s) := by
  apply CallsInvariant.steps (b:=0) (fun loc => loc "encode" _ b _ encodeFn located) path
  refine ⟨fun _ a t => NoArmedTimer t.cursor.store ∧ a=base ∧ FaultEnd tid pc reg s mem t,
    fun _ _ _ h => .inl h.2,?_,end_.2.1 ▸ quiet,rfl,end_⟩
  intro _ _ _ t file desc state deadline _ h found target armed
  exact (h.1 file desc state deadline found target armed).elim

/-- At 0x404a04 the linked store uses .movEdxDisp8 RDX with RDX=0. -/
theorem sortedFaultGame {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (v : Regs) (m : KernelData) (s : Frames)
    (zero : word v 2=0) (src : Readable m (word v 6+(word v 0 <<< 3)) 8) (hole : (Memory.space m).mappingAt? 0=none)
    (tasks : CallsTaskEntry m tid) (quiet : NoArmedTimer m)
    (process : FaultProcess m tid) (low : VectorNull.LowPages (Memory.space m)) :
    CallsSegment L tid obs (fun a u => a=base ∧ FaultEnd tid 0x404a04 2 s m u) 1 base (block 48 b48 v m s) := by
  obtain ⟨u,path,mem,stack,last⟩ := sortedFault v m s zero src hole
  exact faultSegment obs base rfl path ⟨last,mem,stack,sortedCertificate last (mem ▸ tasks) (mem ▸ process) (mem ▸ low)⟩ quiet

/-- At 0x404817, the linked store uses .movImmRbp RBP with RBP=0. -/
theorem bosFaultGame {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (v : Regs) (m : KernelData) (s : Frames)
    (zero : word v 5=0) (count : Writable Img.image.code m (word v 14) 4) (hole : (Memory.space m).mappingAt? 0=none)
    (tasks : CallsTaskEntry m tid) (quiet : NoArmedTimer m)
    (process : FaultProcess m tid) (low : VectorNull.LowPages (Memory.space m)) :
    CallsSegment L tid obs (fun a u => a=base ∧ FaultEnd tid 0x404817 5 s (memStore m (word v 14) (1:BitVec 32)) u)
      1 base (block 22 b22 v m s) := by
  obtain ⟨u,path,mem,stack,last⟩ := bosFault v m s zero count hole
  have frame := KeptBytes.store m (word v 14) (1:BitVec 32)
  obtain ⟨_,eq⟩ := frame.eq
  have after : CallsTaskEntry (memStore m (word v 14) (1:BitVec 32)) tid := eq ▸ tasks.of_tasks rfl rfl
  exact faultSegment obs base rfl path ⟨last,mem,stack,bosCertificate last (mem ▸ after) (mem ▸ process.kept frame) (mem ▸ frame.space ▸ low)⟩ (eq ▸ quiet)

/-- At 0x4048fe, the linked store uses .movByteRdx RDX with RDX=0. -/
theorem scratchFaultGame {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (v : Regs) (m : KernelData) (s : Frames)
    (zero : word v 2=0) (hole : (Memory.space m).mappingAt? 0=none)
    (tasks : CallsTaskEntry m tid) (quiet : NoArmedTimer m) (process : FaultProcess m tid) (low : VectorNull.LowPages (Memory.space m)) :
    CallsSegment L tid obs (fun a u => a=base ∧ FaultEnd tid 0x4048fe 2 s m u) 0 base (block 35 b35 v m s) := by
  have last := scratchFault v m s zero hole
  exact faultSegment obs base rfl (.zero _) ⟨last,rfl,rfl,scratchCertificate last tasks process low⟩ quiet

end ProvableZdr.Llama2c.BuildTokenizer.Encode
