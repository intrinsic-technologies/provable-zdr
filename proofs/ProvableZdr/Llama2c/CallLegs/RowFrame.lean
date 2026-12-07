import ProvableZdr.Llama2c.CallLegs.Contract
import ProvableZdr.Llama2c.CallLegs.Receipts
import ProvableZdr.Llama2c.Game.Carry

namespace ProvableZdr.Llama2c.Composition.CallLegs

open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c Concrete

theorem rowPrefixNext {s t : KernelState} {ds : List Decision} {d : Decision}
    (ex : (Ladder.trace P s ds).ending = .exhausted)
    (go : Engine.step P (Ladder.trace P s ds).state d = .next t []) :
    (Ladder.trace P s (ds ++ [d])).ending = .exhausted ∧
    (Ladder.trace P s (ds ++ [d])).state = t := by
  induction ds generalizing s with
  | nil => simp_all [Ladder.trace, Ladder.exitStatus?]
  | cons a ds ih =>
    simp only [List.cons_append, Ladder.trace] at *
    split at ex <;> try contradiction
    rename_i next events eqn
    split at ex <;> try contradiction
    rename_i h
    simp only [eqn, h] at *
    exact ih ex go

variable {l : Launch} {site : Site} {entry : KernelState} {img : Image KernelData}
  {G : Image.Instrs engineMachine img} {ds : List Decision}

abbrev RowStop (l : Launch) (site : Site) (entry : KernelState) := Back Concrete.carry l site entry

/-- The indexed invariant includes the caller's protected locations and the row's
    current resources. Its index is the physical suffix since admission. -/
structure RowWalk (l : Launch) (site : Site) (entry : KernelState) (G : Image.Instrs engineMachine img)
    (I : List Decision → State img → Prop) where
  safe : ∀ {p x}, I p x → Safe l.initial x.machine l.tid l.ports
  pipe : ∀ {p x}, I p x → PipeFrame l x.machine
  request : ∀ {p x e}, I p x → ¬ RowStop l site entry x.machine → PendingPipe l x.machine e →
    PipeQuiet x.machine ∧ Nonempty (PipeRequest l x.machine e)
  step : ∀ {p x y d}, I p x → ¬ RowStop l site entry x.machine →
    (linuxUserVM img G.knows).step x d = .next y [] → PipeEffects l x.machine d y.machine → I (p ++ [d]) y
  observe : ∀ {p x y d}, I p x → ¬ RowStop l site entry x.machine → ¬ PipeReplyAt l x.machine d →
    (linuxUserVM img G.knows).step x d = .next y [] → Observed l x.machine d
  budget : Nat
  externalStep : ∀ {p x d}, I p x → External d → Engine.step P x.machine d = .reject ∨
    ∃ f a y, d = .trigger f a ∧ (linuxUserVM img G.knows).step x d = .next y [] ∧
      ExpiryContinuation l (RowStop l site entry) y.machine budget
  /-- A pending `read` or `readv` names an open descriptor (`StateFacts.reads`). -/
  reads : ∀ {p x}, I p x → ¬ RowStop l site entry x.machine → PendingReadOpen x.machine l.tid
  /-- A pending call meets the completed-call rules (`StateFacts.calls`). -/
  calls : ∀ {p x}, I p x → ¬ RowStop l site entry x.machine → PendingCallAllowed x.machine l.tid

variable {I : List Decision → State img → Prop}

def RowHeld (l : Launch) (ds : List Decision) (I : List Decision → State img → Prop) (x : State img) :=
  ∃ p, (Ladder.trace P l.initial (ds ++ p)).ending = .exhausted ∧
    atPrefix l (ds ++ p) = x.machine ∧ I p x

theorem rowHeldEntry {x : State img} (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (eqn : atPrefix l ds = x.machine) (start : I [] x) : RowHeld l ds I x :=
  ⟨[], by simpa using ex, by simpa using eqn, start⟩

def rowFrame (ds : List Decision) (device : PipeDevice l) (w : RowWalk l site entry G I) :
    CallerFrame l G (RowStop l site entry) where
  holds := RowHeld l ds I
  safe := fun ⟨_, _, _, inv⟩ => w.safe inv
  keepWithPipe := by
    rintro x y d ⟨p, ex, eqn, inv⟩ before go effects
    have path := rowPrefixNext ex (eqn.symm ▸ (step_next go).1)
    exact ⟨p ++ [d], by simpa [List.append_assoc] using path.1,
      by simpa [List.append_assoc, atPrefix] using path.2, w.step inv before go effects⟩
  pipes := by
    rintro x ⟨_, _, _, inv⟩ before
    refine ⟨w.pipe inv, fun e pending => ?_⟩
    obtain ⟨quiet, ⟨r⟩⟩ := w.request inv before pending
    exact ⟨r, device.transfer pending (w.pipe inv) (w.safe inv) quiet r⟩
  observeOther := fun ⟨_, _, _, inv⟩ => w.observe inv
  expiryBudget := w.budget
  quiet := fun ⟨_, _, _, inv⟩ => w.externalStep inv
  reads := fun ⟨_, _, _, inv⟩ => w.reads inv
  calls := fun ⟨_, _, _, inv⟩ => w.calls inv

/-- Physical postconditions at the successor of the outer RET. Receipts may include
    nested calls. Launch facts and closure of the entering prefix come from admission. -/
structure RowReturn (l : Launch) (site : Site) (entry : KernelState)
    (ds finish : List Decision) (H : Mallocng.HeapState) : Prop where
  atBack : At l site.back (atPrefix l finish)
  popped : reg (atPrefix l finish) .rsp = reg entry .rsp + 8
  charge : CutCharge l (atPrefix l finish)
  heap : HeapAt l finish H
  receipts : WalkReceipts l finish ds finish
  budget : BudgetAt l site.back H
  files : StdioInv l (atPrefix l finish) H
  kernel : KernelFacts l (atPrefix l finish)
  reentry : Reentry (atPrefix l finish)
  saved : Saved l site.back finish
  shutdown : ExitReads (atPrefix l finish).external
  tid : memLoad (atPrefix l finish).external 0x4180a8 32 = BitVec.ofNat 32 l.tid.val
  auxv : H.ctx.initDone = 0 → Readable (atPrefix l finish).external 0x417368 8 ∧
    Auxv (atPrefix l finish) H (memLoad (atPrefix l finish).external 0x417368 64)
  extra : CutExtra site.back l finish H (atPrefix l finish)

theorem RowReturn.back {finish H prior s} (post : RowReturn l site entry ds finish H)
    (start : CutState l site.entry ds prior)
    (ex : (Ladder.trace P l.initial finish).ending = .exhausted)
    (eqn : atPrefix l finish = s) (pipe : PipeFrame l s) : RowStop l site entry s := by
  subst s
  exact ⟨⟨post.atBack, ⟨finish, H, ex, rfl, start.launch, post.heap, post.receipts.closed start.closed,
    post.budget, post.files, post.kernel, post.reentry, post.saved, post.shutdown, fun _ => post.tid,
    fun _ => post.auxv, post.extra⟩, pipe, post.charge⟩, post.popped⟩

/-- Eliminate a native endpoint. The return post sees the physical RET decision and
    its successor. Syscall receipts in the native post have a separate index. -/
theorem rowEndpoint (device : PipeDevice l) (w : RowWalk l site entry G I)
    {H} (start : CutState l site.entry ds H) {mayFault} {S : CallsSpec mayFault}
    {c : S.Ctx} {stack : List (Frame KernelData)} {suffix : Nat} (room : w.budget + 1 ≤ suffix)
    {x : State img} {u : Thread KernelData} {acc}
    (held : (rowFrame ds device w).holds x) (ag : Agrees G.lifting x) (run : Running x l.tid u)
    (alone : OnlyTask x.machine l.tid)
    (ends : CallsEnd (K := G.knows) img S c stack l.tid ReplyHistory [] acc u)
    (normal : ∀ p, I p x → (Ladder.trace P l.initial (ds ++ p)).ending = .exhausted → atPrefix l (ds ++ p) = x.machine →
      ∀ out rs, ReturnThread img stack out u → S.post c out rs →
      ∃ v, Thread.ret img stack out = .next v ∧
        ∀ i y, (linuxUserVM img G.knows).step x (.run i) = .next y [] →
          Agrees G.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
          (Ladder.trace P l.initial ((ds ++ p) ++ [.run i])).ending = .exhausted →
          atPrefix l ((ds ++ p) ++ [.run i]) = y.machine →
          ∃ J, RowReturn l site entry ds ((ds ++ p) ++ [.run i]) J)
    (exitAt : (ExitThread img l.tid (fun _ _ => True) u ∨ HltThread img l.tid (fun _ => True) u) →
      ∀ rs, S.exit c l.tid u rs → ToCut l (RowStop l site entry) x.machine suffix)
    (faultAt : S.StoreFaultEvidence G.knows img l.tid u → ∀ rs, S.fault G.knows c l.tid u rs →
      ToCut l (RowStop l site entry) x.machine suffix) : ToCut l (RowStop l site entry) x.machine suffix := by
  let F := rowFrame ds device w
  obtain ⟨p, ex, eqn, inv⟩ := held
  have hh : F.holds x := ⟨p, ex, eqn, inv⟩
  have returned : ∀ out rs, ReturnThread img stack out u → S.post c out rs →
      ToCut l (RowStop l site entry) x.machine suffix := by
    intro out rs ret post
    obtain ⟨v, pop, next⟩ := normal p inv ex eqn out rs ret post
    by_cases done_ : RowStop l site entry x.machine
    · exact .finish done_
    have inst := ret.step.trans pop
    obtain ⟨_, enabled, _⟩ := G.run_step inst ag run {}
    apply ToCut.weaken _ room
    apply ToCut.turn (w.safe inv) (advanceOfProductive (step_next enabled).1 rfl)
      (facts := StateFacts.of_running ag run)
    intro d passive
    rcases ag.lone_running G run alone inst d with rej | ⟨rfl, sched⟩ |
      ⟨i, y, rfl, go, hr, ha, only, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact .inl (.inl (step_reject.mp rej))
    · exact .inl (.inr ⟨_, rfl, (step_next sched).1⟩)
    · have path := rowPrefixNext ex (eqn.symm ▸ (step_next go).1)
      obtain ⟨J, facts⟩ := next i y go ha hr only path.1 path.2
      have kept := w.step inv done_ go ((F.pipes hh done_).effects (step_next go).1)
      exact .inr ⟨_, (step_next go).1, F.observe hh done_ go,
        .finish (facts.back start path.1 path.2 (w.pipe kept))⟩
    all_goals first | exact F.environment hh trivial (Nat.le_refl _) | exact passive.elim
  cases mayFault with
  | false =>
    rcases ends with ⟨f, o, rs, hf, last, st, fin, post, _⟩ | ⟨halt, rs, h, _⟩
    · exact returned o rs ⟨f, hf, last, st, fin⟩ post
    · exact exitAt halt rs h
  | true =>
    rcases ends with (⟨f, o, rs, hf, last, st, fin, post, _⟩ | ⟨halt, rs, h, _⟩) | ⟨fault, rs, h, _⟩
    · exact returned o rs ⟨f, hf, last, st, fin⟩ post
    · exact exitAt halt rs h
    · exact faultAt fault rs h

end ProvableZdr.Llama2c.Composition.CallLegs
