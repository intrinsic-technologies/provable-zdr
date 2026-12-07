import ProvableZdr.Gate.Contracts.Wire.Covered

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

def actor (s : KernelState) : Decision → Option Tid
  | .resume t _ | .schedule t => some t
  | .reply _ | .run _ => s.external.current
  | _ => none

def engineTurn (s : KernelState) (d : Decision) : Bool := (actor s d).any fun t =>
  t != pid1 && ((s.external.task? t).bind (fun task => s.external.space? task.space)).bind (·.executable) == some 4

/-- Pre-exec child setup belongs to launch even during a parent cleanup interleaving. -/
def gateSite (h : List Edge) (s : KernelState) (d : Decision) := match actor s d with
  | some tid => if tid != pid1 then Site.launch else siteAt h s
  | none => siteAt h s

theorem gateSite_parent_of_ne_launch {h s d site} (outer : gateSite h s d = site) (off : site ≠ .launch) :
    siteAt h s = site := by
  unfold gateSite at outer
  split at outer
  · split at outer
    · exact (off outer.symm).elim
    · exact outer
  · exact outer

/-- Each non-emitting method carries forward the identical plan. An actual
send may extend it by one frame of that site's kind. A blocked or completed
write of bytes from a previously reserved frame carries its existing plan. -/
def SitePolicy (site : Site) (old new : List Frame) : Prop :=
  new = old ∨ ∃ f, new = old ++ [f] ∧ site.output = some f.kind

def NetworkDecision : Decision → Bool | .network .. => true | _ => false

def GatePost (site : Site) (h : List Edge) (s : KernelState) (w : Cursor) (d : Decision) : Prop :=
  match Engine.step P s d with
  | .next u es => ∃ v, Effect installed h w ⟨s,d,u,es⟩ v ∧
      SitePolicy site (planned installed h w) (planned installed (h ++ [⟨s,d,u,es⟩]) v) ∧
      ((installed.nsm.observe ⟨s,d,u,es⟩).1 ≠ [] → site = .attest)
  | .reject => True
  | .gap g => g.isEnvironment = true
  | .brokenInvariant _ => False

def GateCase (site : Site) := ∀ h s w d, Invariant installed h s w →
  NetworkDecision d = false → engineTurn s d = false → gateSite h s d = site →
  GatePost site h s w d

end ProvableZdr.Gate.Proof
