import ProvableZdr.Llama2c.BuildTokenizer.BuildResult
import ProvableZdr.Llama2c.BuildTokenizer.FaultOutput
import ProvableZdr.Llama2c.BuildTokenizer.BuildMalloc
import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenGame
import ProvableZdr.Llama2c.BuildTokenizer.BuildClose
import ProvableZdr.Llama2c.BuildTokenizer.BuildTableFault
import ProvableZdr.Llama2c.BuildTokenizer.BuildRegular
import ProvableZdr.Llama2c.BuildTokenizer.RecordApart

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer Mallocng Musl.Stdio
open Musl.Fmt.Print

def Field.point : Field → Point | .header => .header | .score => .score | .length => .length | .piece => .piece
def Field.next : Field → Point | .header => .first | .score => .length | .length => .alloc | .piece => .finish
def Allocation.point : Allocation → Point | .table => .table | .scores => .scores | .piece => .alloc
def Allocation.next : Allocation → Point | .table => .scores | .scores => .open | .piece => .piece

def FaultLocation (u : Thread KernelData) : Prop :=
  ∃ p ∈ ([0x4044a4,0x40c4c6,0x40c4be,0x40eff0] : List (BitVec 64)), Thread.pc Img.image u=some p

def AtFault (p : Plan) (tid : Tid) (u : Thread KernelData) (rs : Log) : Prop :=
  written p.session u.cursor.store=written p.session p.outer.mem ∧ p.faultFrame tid u rs

theorem nullLocation {K c tid u rs} (fault : FreadNull.spec.fault K c tid u rs) : FaultLocation u := by
  change (if _ then _ else _) at fault
  split at fault
  · obtain ⟨a,_,raw,m,v,_,_,_,_,_,byte,_⟩ := fault
    exact ⟨0x40eff0,by decide,byte.pc⟩
  · refine ⟨(FreadNull.selected c).pc,?_,fault.2.1⟩
    cases FreadNull.selected c <;> decide

/-- The regular and absent destination cases impose only their respective
    actual callee entry conditions. The successful comparison establishes
    the next machine cutpoint with the ordered replies appended. -/
structure RegularAt (p : Plan) (f : Field) (i : Nat) (v : Regs) (m : KernelData) (prior : Log) : Prop where
  ready : ReadReady f p.session v m p.limit
  full : ∀ w, ReadArgs f v w m → ∀ o rs, Fread.regularSpec.post (readCtx f v w m) o rs →
    word o.values 0=1 → ∀ x, RegistersKeptBut [19] o.values x → p.holds f.next i x o.store (prior++rs)
  stop : ∀ w, ReadArgs f v w m → ∀ o rs, Fread.regularSpec.post (readCtx f v w m) o rs →
    word o.values 0=0 → ∀ x, RegistersKeptBut [19] o.values x → ∀ tail,
      Reported .short p.session x o.store tail → SafeLog (prior++(rs++tail))

structure MissingAt (p : Plan) (f : Field) (v : Regs) (m : KernelData) (prior : Log) : Prop where
  site : f=.score ∨ f=.piece
  zero : f.dst v m=0
  ready : NullReadReady f p.session v m p.limit
  output : written p.session m=written p.session p.outer.mem
  fault : ∀ K tid w, ReadArgs f v w m → ∀ u rs, Calls.ImageFaultEvidence K Img.image tid u →
    FreadNull.spec.fault K (readCtx f v w m) tid u rs → p.faultFrame tid u (prior++rs)
  history : ∀ K tid rs u, NullReadEnd K tid f p.session v m rs u → SafeLog (prior++rs)

structure AllocateAt (p : Plan) (a : Allocation) (i : Nat) (c : Call) (prior : Log) : Prop where
  room : a.room c
  call : ∀ w, a.args c w → ∃ hc : HeapCall, hc.call=a.call c w ∧ allocSpec.pre hc w (a.call c w).mem ∧
    ∀ o rs, allocSpec.post hc o rs → p.holds a.next i o.values o.store (prior++rs)

structure FinishAt (p : Plan) (i : Nat) (v : Regs) (m : KernelData) (prior : Log) (t : Tables) (H : HeapState) : Prop where
  piece : PieceRead t H v m i
  heap : HeapInv p.env m H
  injective : AllInjective m
  next : ∀ w, word w 3=BitVec.ofNat 64 (4*(i+1)) → RegistersKeptBut [0,2,3,19] v w →
    let k := memStore m (finalByte t m i) (0:BitVec 8)
    Records t H k (i+1) → p.holds (if i+1=32000 then .close else .score) (i+1) w k prior

structure CloseAt (p : Plan) (v : Regs) (m : KernelData) (prior : Log) (e : CloseEnv) : Prop where
  stack : Writable Img.image.code m (slot v) 8
  call : ∀ w, CloseArgs v w → let c := closeCtx v w m
    CloseRoom e c ∧ (Fclose.invariantSpec p.tid).size (e.context c)≤p.limit
  ret : ∀ w, CloseArgs v w → ∀ o rs, (CloseDirection.spec p.tid).post (e.context (closeCtx v w m)) o rs →
    EpilogueRoom p.outer o.values o.store ∧ NoArmedTimer o.store
  finish : ∀ w, CloseArgs v w → ∀ mid rs, (CloseDirection.spec p.tid).post (e.context (closeCtx v w m)) mid rs →
    ∀ o : Out, p.outer.Returns o → o.store=mid.store → o.values[22]=mid.values[22] → Returned p o (prior++rs)

structure OpenAt (p : Plan) (v : Regs) (m : KernelData) (prior : Log) (e : OpenEnv) : Prop where
  tid : e.tid=p.tid
  streams : e.streams=p.session
  room : BytePieces.Room m (word v 5)
  stack : Writable Img.image.code m (slot v) 8
  call : ∀ w, BytePieces.OpenArgs v w → let c := openCtx v w m
    OpenLayout e c ∧ (Fopen.invariantSpec e.tid).size (e.context c)≤p.limit
  full : ∀ w, BytePieces.OpenArgs v w → ∀ o rs, (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs →
    word o.values 0≠0 → ∀ x, RegistersKeptBut [19] o.values x → p.holds .header 0 x o.store (prior++rs)
  fail : ∀ w, BytePieces.OpenArgs v w → ∀ o rs, (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs →
    word o.values 0=0 → ∀ x, RegistersKeptBut [19] o.values x → MessageReady .openFile e.streams x o.store p.limit ∧
    ∀ tail, Reported .openFile e.streams x o.store tail → SafeLog (prior++(rs++tail))

structure Ready (p : Plan) : Prop where
  code : p.env.code=Img.image.code
  task : p.outer.mem.current=some p.tid
  entry : p.holds .table 0 p.outer.args p.outer.mem []
  allocate : ∀ (a : Allocation) i v m rs, p.holds a.point i v m rs → AllocateAt p a i ⟨v,m⟩ rs
  openFile : ∀ v m rs, p.holds .open 0 v m rs → ∃ e, OpenAt p v m rs e
  read : ∀ (f : Field) i v m rs, p.holds f.point i v m rs → (f=.piece → word v 14≠0) →
    RegularAt p f i v m rs ∨ MissingAt p f v m rs
  first : ∀ v m rs, p.holds .first 0 v m rs → (word v 15).setWidth 32=32000 ∧
    ∀ w, w[3]=⟨64,0⟩ → RegistersKeptBut [3,19,20,21] v w → p.holds .score 0 w m rs
  tableFault : ∀ v m i rs, p.holds .piece i v m rs → word v 14=0 →
    (Memory.space m).mappingAt? 0=none ∧ NoArmedTimer m ∧ SafeLog rs ∧
    written p.session m=written p.session p.outer.mem ∧
    (∀ s u, StepsN Img.image 3 (block 17 b17 v m s) u → p.faultFrame p.tid u rs) ∧
    FaultProcess m p.tid ∧ VectorNull.LowPages (Memory.space m)
  finish : ∀ v m i rs, p.holds .finish i v m rs → ∃ t H, FinishAt p i v m rs t H
  closeFile : ∀ v m rs, p.holds .close 32000 v m rs → ∃ e, CloseAt p v m rs e

/-- The caller supplies its field and heap geometry at reachable cutpoints.
    The postcondition includes the complete vocabulary and the caller's frame. -/
noncomputable def spec : CallsSpec true where
  faultMap := some Img.instrs.knows
  Ctx := Plan
  pre p v m := p.outer.Holds v m ∧ Ready p
  post := Returned
  exit p tid u rs := ExitOneAt p.session tid u ∧ SafeLog rs
  fault K p tid u rs := Calls.ImageFaultEvidence K Img.image tid u ∧ FaultLocation u ∧ SafeLog rs ∧ AtFault p tid u rs
  size p := max p.limit (callsBudget Img.image "fprintf" (Failure.openFile.messageSpec p.session) p.limit)

theorem NullReadEnd.location {K tid f sess v m rs u} (h : NullReadEnd K tid f sess v m rs u) :
    (Calls.ImageFaultEvidence K Img.image tid u ∧ FaultLocation u) ∨ ExitOneAt sess tid u := by
  cases h with
  | fault _ _ _ _ cert site => exact .inl ⟨cert,nullLocation site⟩
  | exit w o x u reads writes args short kept reported stopped => exact .inr stopped

end ProvableZdr.Llama2c.BuildTokenizer.Build
