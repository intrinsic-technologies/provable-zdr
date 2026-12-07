import ProvableZdr.Llama2c.MapWeights.KernelFrame
import ProvableZdr.Llama2c.MapWeights.Dequantize
import ProvableZdr.Llama2c.MapWeights.Table
import ProvableZdr.Llama2c.MapWeights.ReaderFrame
import ProvableZdr.Llama2c.ReadCheckpoint.ExitResources
import ProvableZdr.Llama2c.Basic.Contracts
import ProvableZdr.Llama2c.MapWeights.Fatal
import ProvableZdr.Mallocng.Budget.History

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Compute.Forward Spec.Llama2c Mallocng

abbrev Replies := List (KernelState × Decision)
abbrev Out := Output Value KernelData Reg.count

structure Plan where
  outer : Call
  map : BitVec 64
  env : HeapEnv
  initial : HeapState
  tp : BitVec 64
  keep : List Range
  tid : Tid
  above : Nat

/-- Caller facts for the two prompt bytes in the main frame. -/
structure SentinelLayout (p : Plan) (B : BitVec 64) : Prop where
  base : p.outer.rsp = B - 120
  low : 0x419000 + 1729 ≤ B.toNat
  high : B.toNat < Memory.userLimit
  foreign : ∀ j ∈ [1729,1217], Musl.Stdio.FileHeap.Foreign p.env (B - BitVec.ofNat 64 j) 1
  object : ∀ j ∈ [1729,1217], NumDisjoint (B - BitVec.ofNat 64 j,1) (word p.outer.args 7,104)

def SentinelFrame (p : Plan) (m m' : KernelData) : Prop :=
  ∀ B, SentinelLayout p B → ∀ j ∈ [1729,1217],
    memByte m' (B - BitVec.ofNat 64 j) = memByte m (B - BitVec.ofNat 64 j)

def keep (p : Plan) : List Range :=
  let t := word p.outer.args 6
  [(p.map,ckptLen),(t,28),(t+264,4),(t+272,16),(0x417324,4),(p.outer.rsp,104)]++p.keep

/-- R35 room at the weights malloc sites. Each site follows an ordered
    prefix of charged calls in the same process, with the same initial data base. -/
def SiteRoom (entry : KernelData) (initial : HeapState) : Prop :=
  ∀ (before : List Allocation) (a : Allocation) (after : List Allocation),
    before ++ a :: after = Allocation.all →
    ∀ (m : KernelData) (H : HeapState), m.currentProcess? = entry.currentProcess? →
      H.dataBase = initial.dataBase →
      Budget.Ordinary initial H (before.map Allocation.bytes).reverse 0 →
      DataRoom m H (Budget.need a.bytes)

/-- One entry allowance for the ten requests supplies every reached malloc,
    including the one whose result may be null. -/
theorem SiteRoom.of_entry {entry initial}
    (room : DataRoom entry initial (Allocation.all.map (fun a => Budget.need a.bytes)).sum) :
    SiteRoom entry initial := by
  intro before a after order m H process base history
  apply Budget.prefixRoom room process base
  have spent := history.allowance
  simp only [List.map_reverse, List.sum_reverse, List.map_map, Nat.mul_zero, Nat.add_zero] at spent
  rw [← order, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  change H.dataPages ≤ initial.dataPages + (before.map (fun a => Budget.need a.bytes)).sum at spent
  omega

structure Ready (p : Plan) : Prop where
  task : p.outer.mem.current=some p.tid
  code : p.env.code=Img.image.code
  heap : Llama2c.Calls.HeapHere p.env p.initial p.tp (keep p) p.outer.mem p.outer.rsp 1168 p.above
  tls : word p.outer.args 53=p.tp
  direction : p.outer.args[22].get 1=0
  control : Prelude.Execution.CallingConvention.mxcsrControlBits (p.outer.args[39].get 32)=
    Prelude.Execution.CallingConvention.mxcsrControlBits 0x1f80
  sp : p.outer.rsp.toNat%16=8
  ret : p.outer.Returnable
  currentMap : word p.outer.args 2=p.map+256
  classifier : word p.outer.args 1=0
  destination : word p.outer.args 7=word p.outer.args 6+32
  mapping : Readable p.outer.mem p.map ckptLen
  object : Writable Img.image.code p.outer.mem (word p.outer.args 7) 104
  objectInFrame : Within (word p.outer.args 7,104) (Llama2c.Calls.windowRange p.outer.rsp 1168 p.above)
  callerWords : 104≤p.above
  disjoint : ∀ r∈keep p, NumDisjoint r (word p.outer.args 7,104) ∧ NumDisjoint r (p.outer.rsp-1168,1168)
  nullPage : (Memory.space p.outer.mem).mappingAt? 0=none
  config : Readable p.outer.mem (word p.outer.args 6) 28
  fields : ∀ off val, (off,val)∈([(0,4096),(4,11008),(8,32),(12,32),(16,32),(20,32000),(24,4096)] : List (Nat×Nat)) →
    memLoad p.outer.mem (word p.outer.args 6+BitVec.ofNat 64 off) 32=BitVec.ofNat 32 val
  gs : Readable p.outer.mem 0x417324 4 ∧ memLoad p.outer.mem 0x417324 32=64
  quiet : TableQuiet p.outer.mem
  /-- The release image, builtin TLS and the stack window are foreign to the allocator. -/
  layout : ReadCheckpoint.StdioLayout p.env p.tp p.outer.rsp 1168 p.above
  /-- The weights object lies above the mapper's 1,168-byte call scratch. -/
  objectApart : NumDisjoint (word p.outer.args 7,104) (p.outer.rsp-1168,1168)
  /-- The kernel facts that make a null store fatal. -/
  fatal : Fatal p.outer.mem p.tid
  /-- The ELF header page lies outside every heap region. -/
  header : ((0x400000:BitVec 64),0x190)∈p.env.foreign
  room : SiteRoom p.outer.mem p.initial

/-- The reader receives owned descriptor arrays and the full dequantized
    embedding, together with its return slots, config, GS and mapped bytes. -/
structure Returned (p : Plan) (o : Out) (rs : Replies) : Prop where
  sentinels : SentinelFrame p p.outer.mem o.store
  abi : p.outer.Returns o
  direction : o.values[22].get 1=0
  quiet : TableQuiet o.store
  frame : BytesKept p.outer.mem o.store (keep p)
  kernel : ReaderKernel p.outer.mem o.store
  permissions : Permissions p.env p.outer.mem o.store
  liveFrame : BytesKept p.outer.mem o.store p.initial.allocs
  readable : ∀ r∈keep p, Readable o.store r.1 r.2
  mapping : Readable o.store p.map ckptLen
  /-- Shutdown word loads, permissions and process readiness survive the mapper. -/
  shutdown : ReadCheckpoint.ExitFrame p.outer.mem o.store
  /-- The lone task retains the kernel state required for staged exit. -/
  staged : Staged o.store p.tid
  /-- The owned weights, entry data base and ten actual malloc charges all refer to this heap. -/
  weights : ∃ (ptr : Allocation → BitVec 64) (trace : Allocation → Replies) (H : HeapState),
    rs=Allocation.all.flatMap trace ∧ (∀ a, HeapTrace (some p.tid) replyRule (trace a)) ∧
    HeapInv p.env o.store H ∧ HeapSys o.store ∧
    Llama2c.Calls.HeapHere p.env H p.tp (keep p) o.store p.outer.rsp 1168 p.above ∧
    H.allocs=Allocation.all.foldl (fun old a => (ptr a,a.bytes)::old) p.initial.allocs ∧
    (∀ a, ptr a≠0 ∧ Readable o.store (ptr a) a.bytes ∧ Writable p.env.code o.store (ptr a) a.bytes) ∧
    Object o.store (word p.outer.args 7) p.map (ptr .embedding) (fun f => ptr (.descriptor f)) ∧
    Embedding.Filled p.outer.mem o.store (qAddr p.map .tokens 0) (scaleAddr p.map .tokens 0) (ptr .embedding) Embedding.size ∧
    H.dataBase = p.initial.dataBase ∧
    Budget.Ordinary p.initial H (Allocation.all.map Allocation.bytes).reverse 0

/-- The exact four shutdown ranges supplied at mapper entry, byte for byte. -/
theorem Returned.shutdownBytes {p o rs} (h : Returned p o rs) (cells : ReadCheckpoint.ExitCells p.outer.mem) :
    BytesKept p.outer.mem o.store [(0x416fa8,8),(0x416fe0,8),(0x417328,4),(0x4180a8,4)] := by
  have keep (addr : BitVec 64) (bits : Nat) (member : (addr,bits) ∈ ReadCheckpoint.exitWords)
      (rd : Readable p.outer.mem addr (bits/8)) :=
    memByte_of_memLoad_eq (h.shutdown.memory.words addr bits member rd)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact keep _ 64 (by decide) cells.globals.array.1
  · exact keep _ 64 (by decide) cells.globals.weak.1
  · exact keep _ 32 (by decide) (ReadCheckpoint.exitLockAddress ▸ cells.lock.1)
  · exact keep _ 32 (by decide) cells.tid.1

/-- B's seven reader words and the caller's saved RBX are readable after
    return when the builder's two upper words were included in its keep list. -/
theorem Returned.readerWords {p o rs} (h : Returned p o rs) (upper : (p.outer.rsp+104,16)∈p.keep) :
    Readable o.store p.outer.rsp 104 ∧ Readable o.store (p.outer.rsp+104) 8 := by
  have full := h.readable (p.outer.rsp+104,16) (List.mem_append_right _ upper)
  exact ⟨h.readable (p.outer.rsp,104) (by simp [keep]),full.sub (Nat.le_refl _) (by dsimp; omega)⟩

theorem Returned.nullPage {p o rs} (h : Returned p o rs) (entry : Ready p) :
    (Memory.space o.store).mappingAt? 0=none := h.permissions.zero.trans entry.nullPage

/-- Carry the builder's stack window across the mapper, using the very heap
    returned in the allocation post and the entry's launch-fixed stack range. -/
theorem Returned.callerWindow {p o rs rsp lo hi} (h : Returned p o rs) (entry : Ready p)
    (foreign : Musl.Stdio.FileHeap.Foreign p.env (rsp-BitVec.ofNat 64 lo) (lo+hi))
    (w : Llama2c.Calls.Window p.outer.mem rsp lo hi) : Llama2c.Calls.Window o.store rsp lo hi := by
  obtain ⟨_,_,_,_,_,_,_,heap,_⟩ := h.weights
  exact h.permissions.window entry.code foreign w heap.window.injective

/-- The reply history ends at the failed malloc. No FILE calls or allocator
    requests intervene before the first null-destination instruction. -/
def Fault (p : Plan) (tid : Tid) (t : Thread KernelData) (rs : Replies) : Prop :=
  tid=p.tid ∧ ∃ (before : List Allocation) (a : Allocation) (after : List Allocation)
    (trace : Allocation → Replies) (ptr : Allocation → BitVec 64),
    Allocation.all=before++a::after ∧ (∀ b∈before,ptr b≠0) ∧ ptr a=0 ∧
    rs=(before++[a]).flatMap trace ∧ (∀ b∈before++[a],HeapTrace (some tid) replyRule (trace b)) ∧
    Thread.pc Img.image t=some a.faultPC ∧ (Memory.space t.cursor.store).mappingAt? 0=none

/-- A null store's certificate is replayed at the image's certified register map. -/
noncomputable def spec : CallsSpec true where
  Ctx := Plan
  pre p v m := p.outer.Holds v m ∧ Ready p
  post := Returned
  fault _ := Fault
  faultMap := some Img.instrs.knows

end ProvableZdr.Llama2c.MapWeights
