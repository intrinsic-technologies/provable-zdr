import ProvableZdr.Llama2c.Musl.Fmt.Print.OutputModel

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 Stdio.Formats

/-- Register argument, including the pointer that the machine passes to
strnlen and to the FILE writer. Integer values are signed machine ints. -/
inductive Operand where
  | str (ptr : BitVec 64) (bytes : Bytes)
  | int (x : BitVec 32)

def Operand.value : Operand → ArgVal
  | .str _ bs => .str bs
  | .int x => .int x.toInt

def Operand.kind : Operand → ArgKind
  | .str .. => .pointer
  | .int _ => .int

def Operand.output : Operand → OutputPlan
  | .str _ bs => stringOutput bs
  | .int x => intOutput x

theorem Operand.matches (a : Operand) : a.value.kind=a.kind := by cases a <;> rfl

theorem Operand.writes (a : Operand) : []::a.output.chunks=directiveWrites a.value := by
  cases a with
  | str p bs => exact stringOutputChunks bs
  | int x => exact intOutputChunks x

inductive Item where
  | literal (bs : Bytes)
  | arg (a : Operand)

def Item.segment : Item → Segment
  | .literal bs => .lit bs
  | .arg a => .arg a.kind

def Item.operands : Item → List Operand
  | .literal _ => []
  | .arg a => [a]

def Item.chunks : Item → List Bytes
  | .literal bs => [bs]
  | .arg a => []::a.output.chunks

def Item.bytes (i : Item) := i.segment.bytes

/-- Bind the release's parsed segments to the concrete machine operands. -/
inductive Binds : List Segment → List Operand → List Item → Prop where
  | nil : Binds [] [] []
  | literal {ss ops is} (bs) (rest : Binds ss ops is) : Binds (.lit bs::ss) ops (.literal bs::is)
  | arg {ss ops is} (a : Operand) (rest : Binds ss ops is) : Binds (.arg a.kind::ss) (a::ops) (.arg a::is)

theorem bindItems {segs : List Segment} {ops : List Operand}
    (kinds : ops.map Operand.kind=segs.filterMap Segment.kind) : ∃ is, Binds segs ops is := by
  induction segs generalizing ops with
  | nil =>
    cases ops with
    | nil => exact ⟨[],.nil⟩
    | cons a rest => simp at kinds
  | cons seg tail ih =>
    cases seg with
    | lit bs =>
      obtain ⟨is,rest⟩ := ih kinds
      exact ⟨_,.literal bs rest⟩
    | arg k =>
      cases ops with
      | nil => simp [Segment.kind] at kinds
      | cons a ops =>
        obtain ⟨eq,ks⟩ := List.cons.inj kinds
        subst k
        obtain ⟨is,rest⟩ := ih ks
        exact ⟨_,.arg a rest⟩

theorem Binds.outputs {s args is} (bound : Binds s args is) :
    is.flatMap Item.chunks=writeChunks s (args.map Operand.value) := by
  induction bound with
  | nil => rfl
  | literal bs _ ih => simpa [Item.chunks,writeChunks] using congrArg (bs::·) ih
  | arg a _ ih => simp only [List.flatMap_cons,Item.chunks,a.writes,List.map_cons,writeChunks,ih]

theorem Binds.text {s args is} (bound : Binds s args is) :
    is.flatMap Item.bytes=s.flatMap Segment.bytes := by
  induction bound with
  | nil => rfl
  | literal bs _ ih => simp [Item.bytes,Item.segment,ih]
  | arg a _ ih => simp [Item.bytes,Item.segment,ih]

theorem releaseItems (t : PrintTemplate) (args : List Operand) (types : args.map Operand.kind=t.args) :
    ∃ is, Binds (segments t) args is ∧ is.flatMap Item.bytes=t.bytes ∧
      is.flatMap Item.chunks=writeChunks (segments t) (args.map Operand.value) ∧
      (is.flatMap Item.chunks).flatten=renderTemplate t (args.map Operand.value) := by
  obtain ⟨is,b⟩ := bindItems (types.trans (templateKinds t).symm)
  have ks : (args.map Operand.value).map ArgVal.kind=t.args := by
    simpa [List.map_map,Function.comp_def,Operand.matches] using types
  exact ⟨is,b,b.text.trans (templateBytes t),b.outputs,b.outputs ▸ releaseWrites t _ ks⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
