import ProvableZdr.Llama2c.BuildTokenizer.EncodeResult
import ProvableZdr.Llama2c.BuildTokenizer.EncodeSearchFrame

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Llama2c.ChatLoop Img.Fn.encode
open Prelude.Execution.CallingConvention (mxcsrControlBits)

structure InputLayout where
  seed : KernelData
  sp : BitVec 64
  buf : BitVec 64
  array : BitVec 64
  num : BitVec 64
  object : BitVec 64
  src : Nat → Nat
  controls : BitVec 64 × BitVec 10

def InputLayout.lookupWrites (g : InputLayout) := SearchSite.codepoint.stackWrites g.sp
def InputLayout.collectWrites (g : InputLayout) : List Range := [(g.buf,57)]++g.lookupWrites
def InputLayout.writes (g : InputLayout) := g.collectWrites++emitWrites g.array g.num

structure InputLayout.RegsAt (g : InputLayout) (v : Regs) : Prop where
  sp : word v 4=g.sp
  buf : word v 12=g.buf
  array : word v 5=g.array
  num : word v 14=g.num
  object : word v 13=g.object
  controls : savedControls v=g.controls
  df : v[22].get 1=0

/-- Stack slots used by bsearch are disjoint from scratch, the count and
    the token array. The resident sorted table must admit a search at each
    resulting byte store, with the actual scratch string. -/
structure InputLayout.Room (g : InputLayout) : Prop where
  buf : Musl.Fmt.Region g.seed g.buf 57
  array : Writable Img.image.code g.seed g.array 4608
  num : Writable Img.image.code g.seed g.num 4
  readCount : Readable g.seed g.num 4
  countArray : Apart g.seed g.num 4 g.array 4608
  arrayAway : ∀ r∈g.collectWrites, Apart g.seed g.array 4608 r.1 r.2
  numAway : ∀ r∈g.collectWrites, Apart g.seed g.num 4 r.1 r.2
  scratchAway : ∀ r∈g.lookupWrites, Apart g.seed g.buf 57 r.1 r.2
  low : ∀ r∈g.lookupWrites, r.1.toNat+r.2≤Memory.userLimit
  injective : AllInjective g.seed
  search : ∀ v m key, g.RegsAt v → KeptBytes g.seed m g.writes → CString m g.buf key →
    SearchMemory .codepoint v m key g.src

theorem InputLayout.RegsAt.kept {g v w} (h : InputLayout.RegsAt g v)
    (sp : word w 4=word v 4) (bp : word w 5=word v 5) (r12 : word w 12=word v 12)
    (r13 : word w 13=word v 13) (r14 : word w 14=word v 14)
    (controls : savedControls w=savedControls v) (df : w[22]=v[22]) : g.RegsAt w :=
  ⟨sp.trans h.sp,r12.trans h.buf,bp.trans h.array,r14.trans h.num,r13.trans h.object,controls.trans h.controls,df ▸ h.df⟩

theorem InputLayout.RegsAt.pure {g v w} (h : InputLayout.RegsAt g v)
    (regs : RegistersKeptBut [0,1,2,3,15,19,20,21] v w) : g.RegsAt w := by
  apply h.kept
  all_goals first | exact congrArg (Value.get 64) (regs.get _ (by decide) (by decide))
                  | exact savedControls_of_eq (congrArg (Value.get 64) (regs.get _ (by decide) (by decide)))
                      (congrArg (fun x : Value => mxcsrControlBits (x.get 32)) (regs.get 39 (by decide) (by decide)))
                  | exact regs.get 22 (by decide) (by decide)

theorem InputLayout.Room.bounds {g : InputLayout} (r : g.Room) :
    ∀ x∈g.writes, x.1.toNat+x.2≤Memory.userLimit := by
  intro x hx
  rcases List.mem_append.mp hx with inside|outside
  · rcases List.mem_cons.mp inside with rfl|stack
    · exact r.buf.low
    · exact r.low _ stack
  · rcases List.mem_cons.mp outside with rfl|last
    · exact r.num.1
    · exact List.mem_singleton.mp last ▸ r.array.1

theorem InputLayout.Room.extend {g m k W} (r : InputLayout.Room g) (frame : KeptBytes g.seed m g.writes)
    (step : KeptBytes m k W) (sub : W⊆g.writes) : KeptBytes g.seed k g.writes :=
  frame.absorb step (fun x hx => ⟨x,sub hx,Nat.le_refl _,Nat.le_refl _,r.bounds x (sub hx)⟩)

theorem Stored.across {m k array num ids W} (st : Stored m array num ids) (fr : KeptBytes m k W)
    (rd : Readable m num 4) (cap : ids.length≤1152)
    (arrayAway : ∀ r∈W, Apart m array 4608 r.1 r.2)
    (countAway : ∀ r∈W, Apart m num 4 r.1 r.2) : Stored k array num ids := by
  refine ⟨fr.readable st.read,(fr.load rd.1 countAway).trans st.number,?_⟩
  intro i hi
  have loc : (Assistant.cell array i).toNat=array.toNat+4*i := toNat_add_ofNat st.read.1 (by omega : 4*i<4608)
  have end_ := st.read.1
  refine (fr.load (n:=32) (by change (Assistant.cell array i).toNat+4≤_; omega) ?_).trans (st.cells i hi)
  intro x hx
  exact ((arrayAway x hx).symm.sub end_ (by omega) (by omega)).symm

theorem InputLayout.Room.afterCollect {g m k ids W} (r : InputLayout.Room g)
    (old : KeptBytes g.seed m g.writes) (now : KeptBytes m k W) (sub : W⊆g.collectWrites)
    (st : Stored m g.array g.num ids) (cap : ids.length≤1152) : Stored k g.array g.num ids :=
  st.across now (old.readable r.readCount) cap
    (fun x hx => Apart.of_space' old.space (r.arrayAway x (sub hx)))
    (fun x hx => Apart.of_space' old.space (r.numAway x (sub hx)))

def TextApart (g : InputLayout) (m : KernelData) (p : BitVec 64) (bs : List UInt8) :=
  ∀ r∈g.writes, Apart m p (bs.length+1) r.1 r.2

theorem TextApart.suffix {g m v w k input taken tail} (old : TextApart g m (word v 3) input)
    (text : CString m (word v 3) input) (cut : taken++tail=input) (pos : 0<taken.length)
    (cursor : word w 3=word v 3+BitVec.ofNat 64 (taken.length-1)) (same : Memory.space k=Memory.space m) :
    TextApart g k (word w 3+1) tail := by
  have len := congrArg List.length cut
  simp only [List.length_append] at len
  have p : word w 3+1=word v 3+BitVec.ofNat 64 taken.length := by
    rw [cursor]; change _+BitVec.ofNat 64 1=_
    rw [BitVec.add_assoc,←BitVec.ofNat_add,show taken.length-1+1=taken.length by omega]
  have idx := toNat_add_ofNat text.2.1.1 (by omega : taken.length<input.length+1)
  intro x hx
  rw [p]
  exact Apart.of_space' same ((old x hx).symm.sub text.2.1.1 (by omega) (by omega)).symm

structure InputState (g : InputLayout) (v : Regs) (m : KernelData) (bs : List UInt8) (ids : List Nat) : Prop where
  regs : g.RegsAt v
  frame : KeptBytes g.seed m g.writes
  text : CString m (word v 3) bs
  apart : TextApart g m (word v 3) bs
  al : (word v 0).setWidth 8=(bs.headD 0).toBitVec
  stored : Stored m g.array g.num ids
  valid : Sequence ids
  cap : ids.length+bs.length≤1152

end ProvableZdr.Llama2c.BuildTokenizer.Encode
