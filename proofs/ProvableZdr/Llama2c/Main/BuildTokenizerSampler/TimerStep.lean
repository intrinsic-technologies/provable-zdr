import LinuxUserProofs.VM.TimerExpiry

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

private abbrev Jump := Transfer Value KernelData Target Target.sig Reg.count

private def mapStore (f : KernelData → KernelData) : Jump → Jump
  | .jump l => .jump {l with store := f l.store}
  | .call l c => .call {l with store := f l.store} c
  | .returned o => .returned {o with store := f o.store}
  | .stuck => .stuck

private theorem mapTerm {n : Nat} (cm : X86.UserProcess.CodeMap) (f : KernelData → KernelData)
    (term : Terminator Target Target.sig Reg.count n) (scope : Values Value n) (k : KernelData) :
    term.eval (dialect cm) scope (f k) = mapStore f (term.eval (dialect cm) scope k) := by
  cases term <;> simp only [Terminator.eval] <;> first | rfl | split <;> rfl

private theorem evalExpired {n : Nat} {cm : X86.UserProcess.CodeMap} {body : Body KernelData n}
    (loc : ExpiryLocal cm body) (v : Values Value n) (k : KernelData)
    (f : OpenFileId) (st : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    body.eval (dialect cm) v (expiredKernel k f st dl tm) =
      mapStore (fun m => expiredKernel m f st dl tm) (body.eval (dialect cm) v k) := by
  induction body generalizing k with
  | terminate term => exact mapTerm cm (fun m => expiredKernel m f st dl tm) term v k
  | letOp op args next ih =>
    obtain ⟨commute,_,cont⟩ := loc
    simp only [Block.eval,dialect]
    rw [commute]
    cases op.eval cm (v.select args) k with
    | none => rfl
    | some z =>
      obtain ⟨value,k'⟩ := z
      exact ih cont _ _

variable {img : Image KernelData} (changeStore : KernelData → KernelData)

private theorem mapEnter {f b args m stack t}
    (entry : Thread.Outcome.ofOption (Thread.enter img f b args m stack) = .next t) :
    Thread.Outcome.ofOption (Thread.enter img f b args (changeStore m) stack) =
      .next (t.withStore (changeStore t.cursor.store)) := by
  obtain ⟨F,body,hF,hb,rfl⟩ := Thread.enter_eq_some (Thread.Outcome.ofOption_eq_next.mp entry)
  simp only [Thread.enter,hF,hb,Thread.Outcome.ofOption_some]; rfl

private theorem mapEnterFn {f args m stack t}
    (entry : Thread.Outcome.ofOption (Thread.enterFn img f args m stack) = .next t) :
    Thread.Outcome.ofOption (Thread.enterFn img f args (changeStore m) stack) =
      .next (t.withStore (changeStore t.cursor.store)) := by
  unfold Thread.enterFn at entry ⊢
  split at entry <;> first | cases entry | exact mapEnter changeStore entry

private theorem mapEnterAt {a args m stack t}
    (entry : Thread.Outcome.ofOption (Thread.enterAt img a args m stack) = .next t) :
    Thread.Outcome.ofOption (Thread.enterAt img a args (changeStore m) stack) =
      .next (t.withStore (changeStore t.cursor.store)) := by
  unfold Thread.enterAt at entry ⊢
  split at entry <;> first | cases entry | exact mapEnterFn changeStore entry

private theorem mapTransfer {f b stack t} (tr : Jump)
    (go : Thread.transfer img f b stack tr = .next t) :
    Thread.transfer img f b stack (mapStore changeStore tr) = .next (t.withStore (changeStore t.cursor.store)) := by
  rcases tr with ⟨target,args,m⟩ | ⟨⟨target,args,m⟩,⟨cont,kept,arity,guard⟩⟩ | o | _
  · cases target <;> simp only [mapStore,Thread.transfer] at go ⊢
    all_goals first | exact mapEnter changeStore go | exact mapEnterFn changeStore go
                    | exact mapEnterAt changeStore go | cases go | split at go <;> cases go
  · cases target <;> cases cont <;> simp only [mapStore,Thread.transfer] at go ⊢
    all_goals first | exact mapEnter changeStore go | exact mapEnterFn changeStore go
                    | exact mapEnterAt changeStore go | cases go
  · cases stack with
    | nil => cases go
    | cons frame rest =>
      cases frame with
      | call g k guard =>
        simp only [mapStore,Thread.transfer,Thread.ret] at go ⊢
        split at go
        · rename_i h
          simp only [h,↓reduceIte]
          exact mapEnter changeStore go
        · cases go
      | restorer =>
        simp only [mapStore,Thread.transfer,Thread.ret] at go ⊢
        split at go
        · exact mapEnterAt changeStore go
        · cases go
      | signal _ => cases go
  · cases go

/-- To commute one instruction of a known path with an expiry, only the
current cursor's body needs a locality proof. A jump or call can enter
an arbitrary body at the endpoint. -/
theorem stepExpiredOfLocal {t u : Thread KernelData} (loc : ExpiryLocal img.code t.cursor.body)
    (step : t.step img = .next u) (f : OpenFileId) (st : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    (t.withStore (expiredKernel t.cursor.store f st dl tm)).step img =
      .next (u.withStore (expiredKernel u.cursor.store f st dl tm)) := by
  cases fn : img.func t.fn with
  | none => simp only [Thread.step,fn] at step; cases step
  | some F =>
    by_cases inside : t.index+1 < (F.counts t.label).length
    · rw [Thread.step_inside fn inside] at step
      rw [Thread.step_inside (t:=t.withStore _) fn inside]
      cases move : t.cursor.advance (dialect img.code) (F.counts t.label)[t.index] with
      | none => simp only [move] at step; cases step
      | some c =>
        simp only [move,Thread.Outcome.next.injEq] at step
        subst u
        obtain ⟨advanced,_,_⟩ := loc.advance move f st dl tm
        simp only [Thread.withStore,Cursor.advance]
        rw [advanced]
    · rw [Thread.step_last fn inside] at step
      rw [Thread.step_last (t:=t.withStore _) fn inside]
      change Thread.transfer img t.fn t.label t.stack
        (t.cursor.body.eval (dialect img.code) t.cursor.scope (expiredKernel t.cursor.store f st dl tm)) = _
      rw [evalExpired loc]
      exact mapTransfer _ _ step

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
