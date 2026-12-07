import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Row

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

def Window.writeShape (x : Window) (r : RamState) (w : Write) : Prop :=
  match w.dst with
  | .reg _ => w.n = 64
  | .mem a => w.n % 8 = 0 ∧ x.kind = .write ∧ a = x.addr.eval r ∧ w.n / 8 = x.bytes
  | _ => False

def Window.writeShapes (x : Window) (r : RamState) : List Write → Prop
  | [] => True
  | w :: ws => x.writeShape r w ∧ x.writeShapes r ws

theorem Window.checkWrites {x : Window} {r : RamState} {e : Effect}
    (h : x.writeShapes r e.writes) : ∀ wr ∈ e.writes, wr.Full ∧ ∀ a, wr.component.Covers a →
      x.kind = .write ∧ (Component.mem (x.addr.eval r) x.bytes).Covers a := by
  have member {ws} (all : x.writeShapes r ws) {w} (m : w ∈ ws) : x.writeShape r w := by
    induction ws with
    | nil => cases m
    | cons w' ws ih =>
      rcases List.mem_cons.mp m with rfl | rest
      · exact all.1
      · exact ih all.2 rest
  rintro ⟨dst,value⟩ hw
  have ok := member h hw
  cases dst <;> try exact ok.elim
  case reg idx =>
    change _ = 64 at ok
    subst_vars
    exact ⟨by trivial,fun _ hit => hit.elim⟩
  case mem addr =>
    obtain ⟨byte,kind,equal,size⟩ := ok
    exact ⟨byte,fun _ hit => ⟨kind,by simpa only [Write.component_mem,equal,size] using hit⟩⟩

scoped macro "inverse_raw_guard" : tactic => `(tactic| (
  intro s ip h
  first
  | exact ip
  | exact ⟨ip,h.low,h.mem⟩
  | exact ⟨ip,h⟩
  | exact ⟨⟨ip,h.1.low,h.1.mem⟩,h.2⟩
  | exact ⟨ip,fun _ => by decide⟩))

scoped macro "inverse_kernel_guard" : tactic => `(tactic| (
  intro k ip h
  first
  | exact ip
  | (
    intro time pf
    letI := Platform.Profile.bindings time
    letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel time pf
    letI := dataModel time pf
    first
    | exact ip
    | exact ⟨ip,h.1,h.2⟩
    | exact ⟨ip,h.1,h.2,trivial⟩
    | exact ⟨⟨ip,h.1.1,h.1.2⟩,Nat.lt_of_lt_of_le h.2 (by decide : 2^32 ≤ 2^47)⟩
    | exact ⟨ip,fun _ => by change _ < 2^47; decide⟩)))

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
