import ProvableZdr.Gate.Proof.Machine.Extra.OpenPipeResume
import ProvableZdr.Gate.Proof.Machine.Extra.OpenPipeStep
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedFinal
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealRows
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.CatalogFull
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveFiles

namespace ProvableZdr.Gate.Proof.Extra.OpenPipe
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Sub.HandlerWalks.Live

/-- Rows whose standard table frames alone do not preserve pipe liveness. -/
def changingNumbers : List Nat := [0, 1, 2, 3, 19, 20, 33, 41, 42, 59, 231, 293]

def ChangingRows : Prop :=
  ∀ {nr : BitVec 64} {handler : Handler}, nr.toNat ∈ changingNumbers →
    catalog.lookup nr = some handler → ∀ (raw : RawArguments) {ctx last : Context} {out},
    (handler raw).run ctx = .ok (out, last) → OnlyVsockSockets ctx.kernel →
    Files.DeliveryReady ctx.kernel → LiveTo ctx.kernel last.kernel

private theorem execute (rows : ChangingRows) {nr : BitVec 64} {k raw answers cpu r}
    (member : nr.toNat ∈ changingNumbers) (ran : Syscalls.execute k nr raw answers cpu = .ok r)
    (sockets : OnlyVsockSockets k) (ready : Files.DeliveryReady k) : LiveTo k r.kernel := by
  unfold Syscalls.execute at ran
  cases found : catalog.lookup nr with
  | none => rw [found] at ran; contradiction
  | some handler =>
    rw [found] at ran
    obtain ⟨last, whole, kernel⟩ := Proof.Walk.runOutcome_ok ran
    rw [kernel]
    unfold withDriverReleaseOnReturn at whole
    obtain ⟨out, mid, body, tail⟩ := Handlers.Walk.run_bind_ok whole
    have first := rows member found raw body sockets ready
    dsimp only at tail
    split at tail
    · obtain ⟨_, ctx, read, release⟩ := Handlers.Walk.run_bind_ok tail
      obtain ⟨rfl, _⟩ := Proof.run_getCurrentTask read
      obtain ⟨⟨⟩, after, sweep, done_⟩ := Handlers.Walk.run_bind_ok release
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj done_)
      exact first.trans (PipeFrame.driver sweep).live
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj tail)
      exact first

private theorem stored {k u} (h : KernelFrame.Stored k u) : PipeFrame k u :=
  PipeFrame.same (stored_tables h).1 (congrArg OpenFileTable.openFiles (stored_tables h).2)

theorem reply (rows : ChangingRows) {h s w answers u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.reply answers) = .next u es) :
    LiveTo s.external u.external := by
  cases KernelFrame.reply src.machine step with
  | @syscall tid call r pending ran done_ allowed kept ready noRestore init common forkRows
      openRows ordinaryStorage devices metadata writerSettings st timers exec exitGroup after =>
    apply LiveTo.trans _ (stored st).live
    by_cases changing : (Engine.syscallNumber call.entry.context).toNat ∈ changingNumbers
    · exact execute rows changing ran src.machine.sockets
        (Files.DeliveryReady.of_process src.machine.pid1.pid1Process src.machine.defaultActions)
    have classification : ∀ n ∈ childReplyNumbers, n ∉ changingNumbers →
        ((footprint n).pipes = false ∧ (footprint n).openFiles = false) ∨
          ((footprint n).pipes = false ∧ n ∈ closedReplyNumbers) := by decide
    let handlers := Sub.CatalogFrames.catalogHandlerFrames
    have ht := (RowFrames.of_handlers handlers).execute ran
      (sealed_source_final handlers Handlers.sealedFileRows inv src) inv.endpoint.noKvm
      (handlerAlive inv src call pending ran)
    rcases classification _ allowed changing with ⟨p, f⟩ | ⟨p, c⟩
    · exact (PipeFrame.same (ht.pipes p) (ht.openFiles f)).live
    · exact (PipeFrame.of_files (common c).replied.files (ht.pipes p)).live
  | @exit tid task work r current found phase ran done_ stage release notify st timers outcome after =>
    obtain ⟨last, body, kernel⟩ := Proof.Walk.runOutcome_ok ran
    apply LiveTo.trans _ (stored st).live
    rw [kernel]
    exact (pf_growing (act_pfEdit (fun b => ExitEffects.advance b work none)) body).live
  | @start tid task ctx addr r current found phase ran done_ stores noStore started tasks groups
      st timers rows' =>
    obtain ⟨v, growth, edits⟩ := stores.edits
    have first := growth.induct_state (A := PipeFrame s.external) (.refl _)
      (fun _ _ _ _ _ _ prior => prior.trans (PipeFrame.grow _ _ _ _ _ _))
    exact ((first.trans (PipeFrame.of_stores edits)).trans (stored st)).live

theorem step_of_rows (rows : ChangingRows) {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (old : PipesLive s.external) (step : Engine.step P s d = .next u es) :
    PipesLive u.external := by
  intro id f p hit target
  refine step_of_calls src.machine old ?_ ?_ step hit target
  · rintro answers rfl
    exact reply rows inv src step old
  · rintro tid answers rfl
    exact (resume (src.extra.prefixData src.machine).waits step).live old

end ProvableZdr.Gate.Proof.Extra.OpenPipe
