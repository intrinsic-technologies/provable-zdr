import ProvableZdr.Llama2c.ChatLoop.Output.Balance
import ProvableZdr.Llama2c.Musl.Stdio.PrintInv
import ProvableZdr.Llama2c.ChatLoop.Output.StdoutCore

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Vfprintf

private theorem stackCost {s H fs phase k n W} (frame : KeptBytes k n W)
    (inv : StdioInv s (FileHeap.owns H) fs phase k) (sep : StackApart k fs W) :
    outputUsed s n ≤ outputUsed s k :=
  costOfRoom inv.budget (fun _ => sep.outputRoom frame inv)

private theorem flagsCost {s m p fs} (f : FileAccess m p) (which : p=stdout ∨ p=stderr)
    (away : OutputRetained m p fs [(p,4)]) (v : BitVec 32) : outputUsed s (memStore m p v) ≤ outputUsed s m := by
  have fr := KeptBytes.store m p v
  obtain ⟨_,eq⟩ := fr.eq
  have same : written s (memStore m p v)=written s m := by rw [eq]; rfl
  have cursor (off : Nat) (lo : 4≤off) (hi : off+8≤Musl.Stdio.fileBytes) : field (memStore m p v) p off 64=field m p off 64 := by
    apply fr.load (f.readAt off 8 hi (by decide)).1
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    simpa using f.apartAt off 8 0 4 hi (by decide) (by decide) (by decide) (.inr (by omega))
  apply away.cost (n:=0) which (fun _ _ => fr.load)
  rw [same]; simp [Musl.Stdio.pending,cursor 40 (by decide) (by decide),cursor 56 (by decide) (by decide)]

/-- The FILE preparation before the emitting call spends no output budget. -/
theorem renderCost {c m s H fs phase first} (inv : StdioInv s (FileHeap.owns H) fs phase m)
    (which : stream c=stdout ∨ stream c=stderr) (h : BufferGeometry c fs m first) :
    outputUsed s (renderMem first c m) ≤ outputUsed s m := by
  have clear := KeptBytes.store m (stream c) (memLoad m (stream c) 32 &&& 0xffffffdf)
  have flags : StdioInv s (FileHeap.owns H) fs phase (cleared c m) :=
    flagInvariant inv h.file which h.flags _ (by rw [BitVec.and_assoc]; rfl)
  have cost₀ : outputUsed s (cleared c m) ≤ outputUsed s m := flagsCost h.file which h.flags _
  have error := KeptBytes.store (cleared c m) (errSlot c) (oldError c m)
  have save := h.save.restrict clear.space (fun _ hw => hw)
  have saved := flags.afterStack error save
  have cost₁ := Nat.le_trans (stackCost error flags save) cost₀
  have front := clear.trans error
  have link := h.link.restrict front.space (fun _ hw => hw)
  cases first with
  | false => exact Nat.le_trans (stackCost (KeptBytes.store _ _ _) saved link) cost₁
  | true =>
    have pushed := KeptBytes.store (flagsSaved c m) (coreSlot c) OutputSite.buffered.modePC
    have linked := saved.afterStack pushed link
    have cost₂ := Nat.le_trans (stackCost pushed saved link) cost₁
    have setup := front.trans pushed
    have mode := fun k => Towrite.preserve (n:=k) linked (WriteRequest.fileAccessOfSpace h.file setup.space)
      which ((h.mode rfl).ofSpace setup.space)
    have cost₃ := Nat.le_trans (costOfRoom linked.budget (fun k room => (mode k room).2)) cost₂
    have ready := setup.trans (Towrite.frame _ (stream c))
    exact Nat.le_trans (stackCost (KeptBytes.store _ _ _) (mode 0 (by simpa [OutputRoom] using linked.budget)).1
      (h.link.restrict ready.space (fun _ hw => hw))) cost₃

/-- Through both real stdout wrappers, charge only the emitting child's
    allowance. The dry pass writes only physically separate stack slots.
    Both initial orientations and all writer return values are admitted. -/
theorem publicPrintCost {dry B first s H fs phase} {t : Musl.Fmt.Print.StdoutFormat}
    {a : Print.Context (bufferedSpec (dry:=dry) B (StdoutCore.spec s t) first)} {o rs}
    (post : (Print.wrap false (bufferedSpec B (StdoutCore.spec s t) first)).post a o rs)
    (inv : StdioInv s (FileHeap.owns H) fs phase a.caller.mem)
    (stack : StackApart a.caller.mem fs (Print.writes a.caller false))
    (bind : a.formatter.caller=a.inner) (stdout_ : stream a.formatter.caller=stdout)
    (geo : FormatInv a.formatter first s H fs phase)
    (inspect : ∀ d checked, CoreChild a.formatter.caller d 0 → d.mem=dryMem a.formatter.caller →
      Arrived a.formatter.caller d 2 dryPC → dry.post (a.formatter.inspect d) checked →
      ∃ W, KeptBytes d.mem checked.store W ∧ StackApart d.mem fs W)
    (room : FormatRoom B a.formatter first) :
    outputUsed s o.store ≤ outputUsed s a.caller.mem + (Musl.Fmt.renderTemplate t.template t.values).length := by
  obtain ⟨_,out,arrived,bodyPost,_,store⟩ := post
  have fr := Print.frame a.caller false
  have vmem : a.formatter.caller.mem=Print.linked a.caller false := bind ▸ arrived.child.memory
  have vinv : StdioInv s (FileHeap.owns H) fs phase a.formatter.caller.mem := vmem ▸ inv.afterStack fr stack
  have vcost : outputUsed s a.formatter.caller.mem ≤ outputUsed s a.caller.mem := vmem ▸ stackCost fr inv stack
  obtain ⟨_,d,checked,actual,mid,child,dm,parsed,real,mem,post,bp,go,rest,_,_,_,dryRun⟩ := bodyPost
  have di := dryFrame a.formatter.caller
  have dinv : StdioInv s (FileHeap.owns H) fs phase d.mem := dm ▸ vinv.afterStack di geo.stack
  have dcost : outputUsed s d.mem ≤ outputUsed s a.formatter.caller.mem := dm ▸ stackCost di vinv geo.stack
  obtain ⟨W,writes,apart⟩ := inspect d checked child dm dryRun parsed
  have checkedCost := stackCost writes dinv apart
  obtain ⟨next,g⟩ := geo.inspect d checked child dm dryRun parsed dinv
  have active : AtRender a.formatter actual first := ⟨d,checked,child,dm,parsed,real,bp,mem,go⟩
  have render := mem ▸ renderCost next (.inl stdout_) g
  have admitted := (room.output d child dm dryRun checked parsed actual real bp mem go).2.1
  have linked : actual.mem=(a.formatter.render actual).caller.mem := admitted.1.2
  have after_ := Musl.Fmt.Print.stdoutReturnedBound post.1
  rw [←linked] at after_
  obtain ⟨_,file,away⟩ := geo.render actual active (mem ▸ renderInvariant next (.inl stdout_) g) mid rs post
  have final_ : outputUsed s (restored a.formatter.caller mid.store) ≤ outputUsed s mid.store :=
    flagsCost file (.inl stdout_) away _
  rw [store,rest]
  omega

end ProvableZdr.Llama2c.ChatLoop.Output
