import ProvableZdr.Llama2c.Calls.Outer
import ProvableZdr.Llama2c.Musl.Stdio.FopenInvariantCall

/-!
# `fopen(path, "rb")` call site, for an empty FILE list

`FopenCaller.ready`: `Fopen.Ready` from the caller record (`FopenCaller`, `FopenStatics`,
`FopenData`), the empty list (`a.old = 0`) and the kernel facts the caller holds anyway.

`fopenSite`: the whole precondition of `Fopen.invariantSpec tid` when the FILE list is empty: the
`Persistent` record for any `Before a []` (only `.empty` exists), plus `Holds`, the open target and
`StdioInv`.
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Mallocng

variable {a : Fopen.Context} {below above : Nat}

namespace FopenCaller

/-- **`Fopen.Ready`** for an empty FILE list. -/
theorem ready (h : FopenCaller a below above) (s : FopenStatics a below above) (old : a.old = 0)
    (ret : a.caller.Returnable) (clear : a.caller.args[22].get 1 = 0)
    (files : Spec.Llama2c.FilesAre a.initial a.entryTid a.session a.checkpoint a.tokenizer)
    (fs : a.caller.mem.fileSystem = a.initial.external.fileSystem)
    (resources : Nonempty (OpenEntry.KernelRoom (Fopen.input a.caller) (word a.caller.args 7) a.token))
    (quiet : Musl.CallsReady a.caller.mem) (unarmed : NoArmedTimer a.caller.mem) : Fopen.Ready a := by
  have W := h.window
  have room : OpenEntry.Room a.caller :=
    layout W a.caller rfl rfl (by have := h.deep; omega) h.top h.lit h.table h.str
  refine ⟨room, ret, h.errno, clear, files, fs, resources, quiet, unarmed, ?_⟩
  intro tid e v m inner r saved _ nt opened child dclear
  have cur := replyCurrent r
  exact ⟨h.fdopenReady cur r saved nt opened child dclear (h.room s old cur r saved child),
    h.outerWords s old room cur r saved child⟩

/-- `Fopen.Persistent` for every prior state of an empty FILE list. -/
theorem persistentAny (h : FopenCaller a below above) (s : FopenStatics a below above) (d : FopenData a below above)
    (l : Fopen.Before a []) : Fopen.Persistent l := by
  cases l with
  | empty old => exact persistent h s d old

end FopenCaller

/-- **The `fopen` call site** for an empty FILE list: `Fopen.invariantSpec tid`'s precondition. -/
theorem fopenSite {tid : Tid} (a : Fopen.InvariantContext) {v : Regs} {m : KernelData} {below above : Nat}
    (empty : a.files = []) (h : FopenCaller a.toContext below above) (s : FopenStatics a.toContext below above)
    (d : FopenData a.toContext below above) (old : a.old = 0)
    (holds : a.caller.Holds v m) (cur : a.caller.mem.current = some tid)
    (ret : a.caller.Returnable) (clear : a.caller.args[22].get 1 = 0)
    (files : Spec.Llama2c.FilesAre a.initial a.entryTid a.session a.checkpoint a.tokenizer)
    (fs : a.caller.mem.fileSystem = a.initial.external.fileSystem)
    (resources : Nonempty (OpenEntry.KernelRoom (Fopen.input a.caller) (word a.caller.args 7) a.token))
    (quiet : Musl.CallsReady a.caller.mem) (unarmed : NoArmedTimer a.caller.mem)
    (target : a.kind.target a.streams.pty a.streams.ckpt a.streams.tok = .file a.inode)
    (inv : StdioInv a.streams (FileHeap.owns a.H) a.files a.phase a.caller.mem) :
    (Fopen.invariantSpec tid).pre a v m := by
  refine ⟨⟨holds, cur, h.ready s old ret clear files fs resources quiet unarmed⟩, ?_, target, inv⟩
  obtain ⟨toContext, streams, files', prior, phase⟩ := a
  dsimp only at empty
  subst empty
  exact h.persistentAny s d prior

end ProvableZdr.Llama2c.Calls
