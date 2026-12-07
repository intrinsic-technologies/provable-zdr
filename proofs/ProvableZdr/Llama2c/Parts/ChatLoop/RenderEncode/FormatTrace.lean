import ProvableZdr.Llama2c.Main.Exit.TraceEdges
import ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode.Walk

namespace ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat Llama2c.Main.BuildTokenizerSampler
open Llama2c.Main.Exit Img Certificates.ChatCode.ReachExt Certificates.ChatCode.RegisteredExt

def formatNames : List Sym := ["__errno_location", "__fwritex", "__lctrans", "__lctrans_impl", "__lockfile", "__stdio_write", "__stdout_write", "__strerror_l", "__syscall_ret", "__towrite", "__unlockfile", "memchr", "memcpy", "memset", "pad.part.0", "pop_arg", "printf_core", "sn_write", "sprintf", "strerror", "strnlen", "vfprintf", "vsnprintf", "vsprintf", "wcrtomb", "wctomb"]

private def Writes (f : Sym) := ∀ {e}, image.entry f = some e →
    ∀ b body, e.func.blocks b = some body → BodyKeeps body

private def labelled (f : Sym) (b : Nat) : Bool :=
  f != "printf_core" || printfCoreReachBool b

private theorem labelled_iff {f b} : labelled f b = true ↔ chatReach f b := by
  by_cases h : f = "printf_core"
  · subst f
    rfl
  · simp [labelled, h, Certificates.ChatCode.RegisterExt.chatReach_of_ne_printfCore h]

/-- The weak external symbol is permitted syntactically. Image entry rejects it. -/
private def edge (f : Sym) : Target → Bool
  | .local b => labelled f b
  | .fn g => decide (g ∈ formatNames)
  | .sys | .trap => true
  | _ => false

private def goodAction (f : Sym) : Trace.Action → Bool
  | .jump dest => edge f dest
  | .call dest back => edge f dest && edge f back
  | .ret => true

private def edges (f : Sym) {n} (body : Body KernelData n) : Bool :=
  (Trace.actions body).all (goodAction f)

private def allowed (f : Sym) : Transfer Value KernelData Target Target.sig Reg.count → Prop
  | .jump loc => edge f loc.label = true
  | .call loc k => edge f loc.label = true ∧ edge f k.target = true
  | _ => True

private theorem evalEdges {f n} (body : Body KernelData n) (h : edges f body = true)
    (v : Values Value n) (k : KernelData) : allowed f (body.eval (dialect code) v k) := by
  have good {a} (hTaken : Trace.taken (body.eval (dialect code) v k) = some a) :=
    List.all_eq_true.mp h a (Trace.taken_mem body v k hTaken)
  cases ev : body.eval (dialect code) v k with
  | stuck | returned => trivial
  | jump loc => exact good (a := .jump loc.label) (by rw [ev]; rfl)
  | call loc back => exact Bool.and_eq_true_iff.mp (good (a := .call loc.label back.target) (by rw [ev]; rfl))

private def Checked (f : Sym) := ∀ {e}, image.entry f = some e →
  ∀ {b body}, chatReach f b → e.func.blocks b = some body → edges f body = true

private theorem checkedOfTable {f : Sym} {e : Entry KernelData} {n : Nat}
    (found : image.entry f = some e) (past : ∀ b, n ≤ b → e.func.blocks b = none)
    (table : (List.range n).all (fun b => !labelled f b || (e.func.blocks b).all (edges f)) = true) :
    Checked f := by
  intro e' he b body reach block
  cases Option.some.inj (found.symm.trans he)
  have lt : b < n := by
    apply Nat.lt_of_not_ge
    intro h
    rw [past b h] at block
    contradiction
  have cell := List.all_eq_true.mp table b (List.mem_range.mpr lt)
  simpa only [labelled_iff.mpr reach, Bool.not_true, Bool.false_or, block, Option.all_some] using cell

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
local macro "check_format " name:ident sym:str cert:term : command => do
  let fn := Lean.mkIdent (`ProvableZdr.Llama2c.Img.Fn ++ name.getId ++ `fn)
  let place := Lean.mkIdent (`ProvableZdr.Llama2c.Img ++ Lean.Name.mkSimple ("place_" ++ name.getId.toString))
  let past := Lean.mkIdent (`ProvableZdr.Llama2c.Img.Fn ++ name.getId ++ `blocks_past)
  `(private def $name : { f : Sym // Checked f ∧ Ordinary f ∧ Writes f } :=
      ⟨$sym, checkedOfTable (show image.entry $sym = some ⟨$fn,$place⟩ from rfl)
        ($past $place) (by kernel_rfl),ordinaryOfTable (show image.entry $sym = some ⟨$fn,$place⟩ from rfl) (by kernel_rfl),by
      intro e found b body block
      cases Option.some.inj ((show image.entry $sym = some ⟨$fn,$place⟩ from rfl).symm.trans found)
      first | exact ($cert) b body block | exact guardedKeeps (($cert) b body block)⟩)

open Llama2c.BuildTokenizer.Machine
namespace FormatCerts
check_format __errno_location "__errno_location" FwritexRegion.__errno_location.guardedBlocks
check_format __fwritex "__fwritex" FwritexRegion.__fwritex.guardedBlocks
check_format __lctrans "__lctrans" PrintRegion.__lctrans.guardedBlocks
check_format __lctrans_impl "__lctrans_impl" PrintRegion.__lctrans_impl.guardedBlocks
check_format __lockfile "__lockfile" lockWrites
check_format __stdio_write "__stdio_write" FwritexRegion.__stdio_write.guardedBlocks
check_format __stdout_write "__stdout_write" FwritexRegion.__stdout_write.guardedBlocks
check_format __strerror_l "__strerror_l" PrintRegion.__strerror_l.guardedBlocks
check_format __syscall_ret "__syscall_ret" FwritexRegion.__syscall_ret.guardedBlocks
check_format __towrite "__towrite" FwritexRegion.__towrite.guardedBlocks
check_format __unlockfile "__unlockfile" unlockWrites
check_format memchr "memchr" PrintRegion.memchr.guardedBlocks
check_format memcpy "memcpy" FwritexRegion.memcpy.guardedBlocks
check_format memset "memset" PrintRegion.memset.guardedBlocks
check_format pad_part_0 "pad.part.0" PrintRegion.pad_part_0.guardedBlocks
check_format pop_arg "pop_arg" PrintRegion.pop_arg.guardedBlocks
check_format printf_core "printf_core" ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode.printf_core.guardedBlocks
check_format sn_write "sn_write" FwritexRegion.sn_write.guardedBlocks
check_format sprintf "sprintf" ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode.sprintf.guardedBlocks
check_format strerror "strerror" PrintRegion.strerror.guardedBlocks
check_format strnlen "strnlen" PrintRegion.strnlen.guardedBlocks
check_format vfprintf "vfprintf" ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode.vfprintf.guardedBlocks
check_format vsnprintf "vsnprintf" ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode.vsnprintf.guardedBlocks
check_format vsprintf "vsprintf" ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode.vsprintf.guardedBlocks
check_format wcrtomb "wcrtomb" PrintRegion.wcrtomb.guardedBlocks
check_format wctomb "wctomb" PrintRegion.wctomb.guardedBlocks

private def catalog : List {f : Sym // Checked f ∧ Ordinary f ∧ Writes f} := [__errno_location,__fwritex,__lctrans,__lctrans_impl,__lockfile,__stdio_write,__stdout_write,__strerror_l,__syscall_ret,__towrite,__unlockfile,memchr,memcpy,memset,pad_part_0,pop_arg,printf_core,sn_write,sprintf,strerror,strnlen,vfprintf,vsnprintf,vsprintf,wcrtomb,wctomb]

theorem facts {f : Sym} (mem : f ∈ formatNames) : Checked f ∧ Ordinary f ∧ Writes f := by
  have eq : catalog.map Subtype.val = formatNames := rfl
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp (eq.symm ▸ mem)
  exact c.property
end FormatCerts

private def Frames (frames : List (Frame KernelData)) : Prop :=
  ∀ fr ∈ frames, ∃ f k pc, fr = .call f k pc ∧ f ∈ formatNames ∧ chatReach f k

private structure LocalCursor (t : Thread KernelData) : Prop where
  member : t.fn ∈ formatNames
  reach : chatReach t.fn t.label
  callers : Frames t.stack
  targets : edges t.fn t.cursor.body = true
  writes : BodyKeeps t.cursor.body

private theorem memberChat {f : Sym} (hf : f ∈ formatNames) : chatAllocMember f := by
  have ok : formatNames.all (fun g => decide (g ∈ Certificates.ChatCode.Closure.chatNames)) = true := by decide +kernel
  exact .inl (of_decide_eq_true (List.all_eq_true.mp ok _ hf))

private theorem LocalCursor.point {t} (h : LocalCursor t) : Point t := by
  refine ⟨memberChat h.member,h.reach,?_,fun eq => ?_,(FormatCerts.facts h.member).2.1,h.writes⟩
  · intro fr hf
    obtain ⟨f,k,pc,eq,mem,reach⟩ := h.callers fr hf
    exact ⟨f,k,pc,eq,memberChat mem,reach⟩
  · exact (by decide : "main" ∉ formatNames) (eq ▸ h.member)

private theorem tailWrites {n} {body : Body KernelData n} (h : BodyKeeps body) {ops args k c}
    (go : body.advance (dialect code) ops args k = some c) : BodyKeeps c.body := by
  induction ops generalizing n k with
  | zero => cases go; exact h
  | succ n ih =>
    cases body with
    | terminate term => cases go; exact h
    | letOp op vals rest =>
      simp only [Block.advance] at go
      split at go
      · exact ih h.2 go
      · contradiction

private theorem atBlock {f b args k frames t}
    (enter : Thread.enter image f b args k frames = some t)
    (member : f ∈ formatNames) (reach : chatReach f b) (callers : Frames frames) :
    LocalCursor t := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enter_eq_some enter
  obtain ⟨e,he,rfl⟩ := Image.func_eq_some found
  exact ⟨member,reach,callers,(FormatCerts.facts member).1 he reach block,(FormatCerts.facts member).2.2 he _ _ block⟩

private theorem atFunction {caller f args k frames t}
    (enter : Thread.enterFn image f args k frames = some t)
    (ok : edge caller (.fn f) = true) (callers : Frames frames) : LocalCursor t := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enterFn_eq_some enter
  have member : f ∈ formatNames := of_decide_eq_true ok
  apply atBlock (Thread.enter_of_blocks found block ..) member _ callers
  by_cases h : f = "printf_core"
  · subst f
    cases Option.some.inj ((show image.func "printf_core" = some (Fn.printf_core.ir place_printf_core) from rfl).symm.trans found)
    rfl
  · rw [Certificates.ChatCode.RegisterExt.chatReach_of_ne_printfCore h]
    trivial

private theorem push {f k pc frames} (member : f ∈ formatNames) (reach : chatReach f k)
    (prior : Frames frames) : Frames (.call f k pc :: frames) := by
  intro fr mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨f,k,pc,rfl,member,reach⟩
  · exact prior fr mem

private theorem transfer {f b frames u} (member : f ∈ formatNames)
    (prior : Frames frames) (tr : Transfer Value KernelData Target Target.sig Reg.count)
    (ok : allowed f tr) (go : Thread.transfer image f b frames tr = .next u) : LocalCursor u := by
  cases tr with
  | stuck => contradiction
  | returned o =>
    cases frames with
    | nil => contradiction
    | cons fr rest =>
      obtain ⟨g,k,pc,rfl,mem,reach⟩ := prior fr List.mem_cons_self
      simp only [Thread.transfer_returned,Thread.ret_call] at go
      split at go
      · exact atBlock (Thread.Outcome.ofOption_eq_next.mp go) mem reach
          (fun fr h => prior fr (List.mem_cons_of_mem _ h))
      · contradiction
  | jump loc =>
    obtain ⟨target,args,k⟩ := loc
    cases target with
    | «local» _ => exact atBlock (Thread.Outcome.ofOption_eq_next.mp go) member (labelled_iff.mp ok) prior
    | fn _ => exact atFunction (caller := f) (Thread.Outcome.ofOption_eq_next.mp go) ok prior
    | dyn | sigreturn => contradiction
    | sys | trap => contradiction
  | call loc ret =>
    obtain ⟨target,args,k⟩ := loc
    obtain @⟨_,dest,kept,arity,pc⟩ := ret
    cases dest with
    | «local» r =>
      have nextFrames := push (pc := pc) member (labelled_iff.mp ok.2) prior
      cases target with
      | «local» _ => exact atBlock (Thread.Outcome.ofOption_eq_next.mp go) member (labelled_iff.mp ok.1) nextFrames
      | fn _ => exact atFunction (caller := f) (Thread.Outcome.ofOption_eq_next.mp go) ok.1 nextFrames
      | dyn | sigreturn => have bad := ok.1; contradiction
      | sys | trap => contradiction
    | _ => cases target <;> contradiction

private theorem step {t u} (h : LocalCursor t)
    (go : t.step image = .next u) : LocalCursor u := by
  cases found : image.func t.fn with
  | none => simp [Thread.step,found] at go
  | some F =>
    by_cases inner : t.index + 1 < (F.counts t.label).length
    · rw [Thread.step_inside found inner] at go
      split at go
      · rename_i cur advance
        cases go
        refine ⟨h.member,h.reach,h.callers,by unfold edges; rw [Trace.advance_actions advance]; exact h.targets,?_⟩
        exact tailWrites h.writes advance
      · contradiction
    · rw [Thread.step_last found inner] at go
      exact transfer h.member h.callers _ (evalEdges _ h.targets _ _) go


theorem formatTrace {a m t k u}
    (entered : Thread.enterFn image "sprintf" a m [] = some t) (path : StepsN image k t u) :
    Walk t u ∧ Point u := by
  have head : LocalCursor t := atFunction (caller := "chat") entered (by decide +kernel) (by simp [Frames])
  clear entered
  induction path with
  | zero => exact ⟨.nil _,head.point⟩
  | succ go _ ih =>
    obtain ⟨tail,last⟩ := ih (step head go)
    exact ⟨.cons head.point go tail,last⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode
