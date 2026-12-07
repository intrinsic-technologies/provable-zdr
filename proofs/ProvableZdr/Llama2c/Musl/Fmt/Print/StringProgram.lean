import ProvableZdr.Llama2c.Musl.Fmt.Print.StringReadyArg
import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfStack

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Stdio.Formats

structure SnFinal (B D : BitVec 64) (L : Nat) (core : Call) (m : KernelData) : Prop where
  kept : KeptBytes core.mem m (snWall B D L)
  file : ∃ k q, k+q=L ∧ SnFile B D L k q m
  flags : memLoad m (stringFile B) 32=0

theorem readyNil {B D L core p n prev i m} (h : SnHead B D L core [] p (n+prev) i m) :
    EmitReady (snChoice B D L) core (B+64#64) (stringFile B) L (SnFinal B D L core) [] p n prev m := by
  have text : ProvableZdr.Llama2c.CString m p [] := h.stringAt h.fmt h.fmtAway
  have done_ : n+prev=L := h.remain
  have f := h.file.choose_spec.choose_spec.2
  have lo := h.fileNat
  have bound := f.bound
  refine ⟨⟨h.saved,?_,by unfold intMax; omega,done_,text.head.1,text.head.2⟩,h.kept,done_ ▸ h.file,h.flags⟩
  rw [h.slotFile]; intro eq; have := congrArg BitVec.toNat eq; rw [lo] at this; simp at this

/-- A sequence of bare strings and nonempty ordinary literals. -/
inductive SnItems : List Item → Prop
  | nil : SnItems []
  | str {ptr bs rest} : SnItems rest → SnItems (.arg (.str ptr bs)::rest)
  | lit {bs rest} : bs≠[] ∧ 37∉bs ∧ 0∉bs → SnHead.NextDirective rest → SnItems rest → SnItems (.literal bs::rest)

theorem SnItems.ready {B D L core items} (seq : SnItems items) (tables : SnTables B D L core.mem)
    (df : core.args[22].get 1=0) {p n prev i m} (h : SnHead B D L core items p (n+prev) i m) :
    EmitReady (snChoice B D L) core (B+64#64) (stringFile B) L (SnFinal B D L core) items p n prev m := by
  induction seq generalizing p n prev i m with
  | nil => exact readyNil h
  | str _ ih => exact readyString h tables df (fun _ head => ih head)
  | lit ord next _ ih => exact readyLiteral h ord next df (fun _ head => ih head)

def stringItems (f : StringFormat) (a b : Operand) : List Item :=
  match f with
  | .pair => [.arg a,.arg b]
  | .user => [.literal (ascii "[INST] "),.arg a,.literal (ascii " [/INST]")]
  | .system => [.literal (ascii "[INST] <<SYS>>\n"),.arg a,.literal (ascii "\n<</SYS>>\n\n"),
    .arg b,.literal (ascii " [/INST]")]

theorem releaseStrings (f : StringFormat) (p q : BitVec 64) (a b : Bytes) :
    SnItems (stringItems f (.str p a) (.str q b)) := by
  cases f <;> unfold stringItems
  all_goals repeat' first | exact .nil | apply SnItems.str |
    (apply SnItems.lit (by decide +kernel) (by first | exact Or.inl rfl | exact Or.inr ⟨_,_,_,rfl⟩))

theorem stringBindings (f : StringFormat) (p q : BitVec 64) (a b : Bytes) :
    let items := stringItems f (.str p a) (.str q b)
    Binds (segments (.string f)) (items.flatMap Item.operands) items := by
  cases f <;> simp only [stringItems,segments,List.flatMap_cons,List.flatMap_nil,Item.operands,List.cons_append,List.nil_append]
  · exact .arg (.str p a) (.arg (.str q b) .nil)
  · exact .literal _ (.arg (.str p a) (.literal _ .nil))
  · exact .literal _ (.arg (.str p a) (.literal _ (.arg (.str q b) (.literal _ .nil))))

abbrev callItems (c : PrintCall) := stringItems c.format (.str (word c.args 2) c.first) (.str (word c.args 1) c.second)

def snContext (c : PrintCall) (core : Call) : EmitContext (stringSink (output c).1)
    (snWriterSpec (stringBase c) (output c).1 (payload c).length) :=
  ⟨core,(callItems c).flatMap Item.operands,callItems c,SnFinal (stringBase c) (output c).1 (payload c).length core,
    snChoice (stringBase c) (output c).1 (payload c).length⟩

theorem snContextBytes (c : PrintCall) (core : Call) :
    (snContext c core).bytes (.string c.format)=payload c := by
  cases f : c.format <;> simp only [EmitContext.bytes,EmitContext.values,snContext,callItems,payload,f,
    stringItems,List.flatMap_cons,List.flatMap_nil,Item.operands,List.cons_append,List.nil_append,List.map_cons,
    List.map_nil,Operand.value,renderTemplate,ArgVal.render,StringFormat.render]

end ProvableZdr.Llama2c.Musl.Fmt.Print
