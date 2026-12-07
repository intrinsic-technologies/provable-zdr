import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt
import ProvableZdr.Llama2c.Certificates.ChatCode.ReachExt
import ProvableZdr.Llama2c.Certificates.ChatCode.DeadRspNeutral
import ProvableZdr.Llama2c.Certificates.ChatCode.EpilogueFp
import ProvableZdr.Llama2c.Musl.Stdio.Interior

/-! Generalized registration structures (`ChatRegisteredExt` and `ChatRegisteredFull`)
    for `chat`'s closure (`chatMaxDepth = 8360`, closed-set `DeadBlock`,
    optional static reachability `chatReach`, `DeadRspNeutral`, `DeadJumpOk`,
    and `EpilogueFpBlock`).

    `ChatRegisteredFull f` is an `abbrev` directly for the framework's
    `ProvableZdr.Llama2c.Musl.Stdio.Interior.RegisteredFor chatDepth chatMaxDepth chatMember f
      chatReach chatIsNeutral chatIsEpilogue`.
-/

namespace ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img (image code instrs namesNodup entries)
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Closure
open ProvableZdr.Llama2c.Certificates.ChatCode.Block
open ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
open ProvableZdr.Llama2c.Certificates.ChatCode.Register
open ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt
open ProvableZdr.Llama2c.Certificates.ChatCode.ReachExt
open ProvableZdr.Llama2c.Certificates.ChatCode.DeadRspNeutral
open ProvableZdr.Llama2c.Certificates.ChatCode.EpilogueFp

/-- Generalized registration evidence for one member of `chat`'s closure at
    `chatMaxDepth = 8360` with unrestricted reachability and no dead-RSP blocks. -/
structure ChatRegisteredExt (f : Sym) : Prop where
  present : ∃ e, image.entry f = some e
  entryDepth : ∀ e, image.entry f = some e → chatDepth f e.func.entry = 0
  table : ∀ e (found : image.entry f = some e) b, (e.func.blocks b).isSome = true →
    BlockCertificateExt e.func f b ((instrs.fn f e found).instrs b)
  live : ∀ e (found : image.entry f = some e) b, (e.func.blocks b).isSome = true →
    (4,4) ∈ ((instrs.fn f e found).instrs b).map ∨ DeadBlock e.func b
  locality : ∀ e, image.entry f = some e → ∀ b body, e.func.blocks b = some body → ExpiryLocal code body

/-- Lift any 248-bounded `ChatRegistered f` proof directly into `ChatRegisteredExt f`. -/
theorem ChatRegistered.toExt {f : Sym} (h : ChatRegistered f) : ChatRegisteredExt f where
  present := h.present
  entryDepth := h.entryDepth
  table e found b present := blockCertificate_toExt (h.table e found b present)
  live e found b present := h.live e found b present
  locality := h.locality

/-- `DeadRspNeutral` block predicate for `chat`'s closure (`printf_core` blocks
    `[54, 109, 560, 565, 566]`; empty for every other symbol). -/
def chatIsNeutral : Sym → Nat → Prop
  | "printf_core" => fun b => (b == 54 || b == 109 || b == 560 || b == 565 || b == 566) = true
  | _ => fun _ => False

/-- `EpilogueFpBlock` predicate `(fn, b, fpOff, fpDelta)` for `chat`'s closure
    (`printf_core` `b567` with `fpOff = 8`, `fpDelta = 40`; empty elsewhere). -/
def chatIsEpilogue : Sym → Nat → Nat → Nat → Prop
  | "printf_core" => fun b fpOff fpDelta => b = 567 ∧ fpOff = 8 ∧ fpDelta = 40
  | _ => fun _ _ _ => False

/-- Full closure-shape registration evidence for `chat`, backed directly by the
    framework's `ProvableZdr.Llama2c.Musl.Stdio.Interior.RegisteredFor`. -/
abbrev ChatRegisteredFull (f : Sym) : Prop :=
  ProvableZdr.Llama2c.Musl.Stdio.Interior.RegisteredFor chatDepth chatMaxDepth chatMember f
    chatReach chatIsNeutral chatIsEpilogue

theorem chatReach_of_ne_printfCore {f : Sym} (hne : f ≠ "printf_core") :
    chatReach f = fun _ => True := by
  unfold chatReach
  split
  · exact absurd rfl hne
  · rfl

theorem chatIsNeutral_of_ne_printfCore {f : Sym} (hne : f ≠ "printf_core") (b : Nat) :
    ¬ chatIsNeutral f b := by
  unfold chatIsNeutral
  split
  · exact absurd rfl hne
  · exact id

theorem chatIsEpilogue_of_ne_printfCore {f : Sym} (hne : f ≠ "printf_core")
    (b fpOff fpDelta : Nat) : ¬ chatIsEpilogue f b fpOff fpDelta := by
  unfold chatIsEpilogue
  split
  · exact absurd rfl hne
  · exact id

/-- Lift any `ChatRegisteredExt f` (`f ≠ "printf_core"`) directly into the
    framework's `Interior.RegisteredFor` (`ChatRegisteredFull f`). -/
theorem ChatRegisteredExt.toFull {f : Sym} (hne : f ≠ "printf_core") (h : ChatRegisteredExt f) :
    ChatRegisteredFull f where
  present := h.present
  entryDepth := h.entryDepth
  reachClosed e _ := by
    rw [chatReach_of_ne_printfCore hne]
    exact reachClosed_true e.func
  table e found b _ present := h.table e found b present
  deadJump e found b _ _ _ _ := DeadJumpOk.vacuous fun b' hdead => by
    rcases hdead with hn | ⟨fpOff, fpDelta, hep⟩
    · exact chatIsNeutral_of_ne_printfCore hne b' hn
    · exact chatIsEpilogue_of_ne_printfCore hne b' fpOff fpDelta hep
  neutral e found b _ _ hn := (chatIsNeutral_of_ne_printfCore hne b hn).elim
  epilogue e found b fpOff fpDelta _ _ hep :=
    (chatIsEpilogue_of_ne_printfCore hne b fpOff fpDelta hep).elim
  live e found b _ present :=
    match h.live e found b present with
    | .inl hl => .inl hl
    | .inr hd => .inr (.inr (.inr hd))
  locality e found b _ body hbody := h.locality e found b body hbody

/-- Reachability-guarded block sequence helper for partial-reachability functions
    like `printf_core`. -/
def BlockCertificateReach (F : Func KernelData) (R : Nat → Prop) (f : Sym) (b : Nat)
    (is : InstrsOn KernelData Target Target.sig Reg.count) : Prop :=
  R b → BlockCertificateExt F f b is

inductive SequenceReach (F : Func KernelData) (R : Nat → Prop) (f : Sym) :
    Nat → List (InstrsOn KernelData Target Target.sig Reg.count) → Prop where
  | nil {offset} : SequenceReach F R f offset []
  | cons {offset head tail} (checked : BlockCertificateReach F R f offset head)
      (rest : SequenceReach F R f (offset + 1) tail) :
      SequenceReach F R f offset (head :: tail)

theorem SequenceReach.get {F R f offset blocks} (seq : SequenceReach F R f offset blocks) (i : Nat)
    (inside : i < blocks.length) (default : InstrsOn KernelData Target Target.sig Reg.count) :
    BlockCertificateReach F R f (offset + i) (blocks.getD i default) := by
  induction seq generalizing i with
  | nil => simp at inside
  | cons head rest ih =>
    cases i with
    | zero => exact head
    | succ i =>
      simpa only [List.getD_cons_succ, Nat.add_right_comm, Nat.add_assoc, Nat.succ_eq_add_one] using
        ih i (by simpa using inside)

theorem SequenceReach.atBlock {F R f head rest} (checked : SequenceReach F R f 0 (head :: rest))
    {b} (inside : b < (head :: rest).length) :
    BlockCertificateReach F R f b ((head :: rest).getD b head) := by
  simpa only [Nat.zero_add] using checked.get b inside head

/-- Assemble a `ChatRegisteredExt` proof from an extended block sequence,
    locality table, and entry-liveness proof. -/
macro "chat_register_symbol_ext" sym:str fn:ident place:ident iseq:ident past:ident first:ident
    tables:term "," localBlocks:term "," liveBlocks:term : tactic => `(tactic|
  (have entryFound : image.entry $sym = some ⟨$fn,$place⟩ :=
     Image.ofList_entry (code := code) namesNodup (e := ⟨$fn,$place⟩)
       (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl
   constructor
   · exact ⟨_, entryFound⟩
   · intro e found
     cases Option.some.inj (entryFound.symm.trans found)
     rfl
   · intro e found b present
     cases Option.some.inj (entryFound.symm.trans found)
     change BlockCertificateExt (Entry.func (⟨$fn,$place⟩ : Entry KernelData)) $sym b (List.getD $iseq b ($first $place))
     apply SequenceExt.atBlock $tables
     apply Nat.lt_of_not_ge
     intro h
     have absent : (Entry.func (⟨$fn,$place⟩ : Entry KernelData)).blocks b = none := $past $place b h
     rw [absent] at present
     contradiction
   · intro e found b present
     cases Option.some.inj (entryFound.symm.trans found)
     exact $liveBlocks b present
   · intro e found b body registered
     cases Option.some.inj (entryFound.symm.trans found)
     exact $localBlocks b body registered))

end ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
