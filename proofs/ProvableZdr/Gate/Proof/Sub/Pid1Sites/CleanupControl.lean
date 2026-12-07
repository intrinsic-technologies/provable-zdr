import ProvableZdr.Gate.Proof.Sub.EmitCuts.Classify
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill.SleepReturn
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill.Woken

/-! # PID 1's positions while the cleanup site owns it

`cleanupTable` lists PID 1's positions, an instruction and the CALL sites of its live frames
(innermost first), reachable from the three cleanup entries without passing a site PC:
* `gate_stop` at `0x400083`, which retires the stack (any chain);
* the launch return `0x400ecf` with `rax < 0`, under `gate_main`'s boot frame (`0x40000a`): the
  `js` at `0x400ed2` goes to `gate_main`'s epilogue `0x4009a6`, whose RET reaches `0x40000f`,
  which jumps to `gate_stop`;
* the overflow cleanup `0x40398d` in `gate_phase`'s clock arm, under the REP caller chain
  `[0x400020, 0x400eca, 0x40000a]`; its RET path returns through `record_phase` to the site PC
  `0x400ecf`.
`cleanupChecked` checks, against every census `StepKind`, that each step from a listed position
lands on a listed position or a site PC. `cleanup_control` carries the table along the history
with `site_control_of_rows`. The only SYSCALL instructions in the table are the six cleanup
wrappers (`cleanupSyscalls`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1Sites
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov
open ProvableZdr.Gate.Contracts.Wire

def cleanupTable : List (Nat × List Nat) := [
  (0x40000f,[]), (0x400025,[0x400eca,0x40000a]), (0x400028,[0x400eca,0x40000a]), (0x40002a,[0x400eca,0x40000a]),
  (0x40002d,[0x400eca,0x40000a]), (0x400034,[0x400eca,0x40000a]), (0x400039,[0x400eca,0x40000a]), (0x40003b,[0x400eca,0x40000a]),
  (0x40003e,[0x400eca,0x40000a]), (0x400043,[0x400eca,0x40000a]), (0x400046,[0x400eca,0x40000a]), (0x400047,[0x40003e,0x400eca,0x40000a]),
  (0x400047,[0x40008f]), (0x400049,[0x40003e,0x400eca,0x40000a]), (0x400049,[0x40008f]), (0x400050,[0x40003e,0x400eca,0x40000a]),
  (0x400050,[0x40008f]), (0x400057,[0x40003e,0x400eca,0x40000a]), (0x400057,[0x40008f]), (0x40005a,[0x40003e,0x400eca,0x40000a]),
  (0x40005a,[0x40008f]), (0x40005c,[0x40003e,0x400eca,0x40000a]), (0x40005c,[0x40008f]), (0x400063,[0x40003e,0x400eca,0x40000a]),
  (0x400063,[0x40008f]), (0x40006a,[0x40003e,0x400eca,0x40000a]), (0x40006a,[0x40008f]), (0x40006d,[0x40003e,0x400eca,0x40000a]),
  (0x40006d,[0x40008f]), (0x40006f,[0x40003e,0x400eca,0x40000a]), (0x40006f,[0x40008f]), (0x400076,[0x40003e,0x400eca,0x40000a]),
  (0x400076,[0x40008f]), (0x40007d,[0x40003e,0x400eca,0x40000a]), (0x40007d,[0x40008f]), (0x400080,[0x40003e,0x400eca,0x40000a]),
  (0x400080,[0x40008f]), (0x400082,[0x40003e,0x400eca,0x40000a]), (0x400082,[0x40008f]), (0x40008a,[]),
  (0x40008f,[]), (0x400094,[]), (0x400096,[]), (0x40009d,[]),
  (0x4000a4,[]), (0x4000a7,[]), (0x4000a9,[]), (0x4000ae,[]),
  (0x4000b0,[]), (0x400220,[0x4006a7,0x40008a]), (0x400220,[0x4006f7,0x40008a]), (0x400220,[0x4008d6,0x40008a]),
  (0x400220,[0x403a28,0x400020,0x400eca,0x40000a]), (0x400222,[0x4006a7,0x40008a]), (0x400222,[0x4006f7,0x40008a]), (0x400222,[0x4008d6,0x40008a]),
  (0x400222,[0x403a28,0x400020,0x400eca,0x40000a]), (0x400224,[0x4006a7,0x40008a]), (0x400224,[0x4006f7,0x40008a]), (0x400224,[0x4008d6,0x40008a]),
  (0x400224,[0x403a28,0x400020,0x400eca,0x40000a]), (0x400227,[0x4006a7,0x40008a]), (0x400227,[0x4006f7,0x40008a]), (0x400227,[0x4008d6,0x40008a]),
  (0x400227,[0x403a28,0x400020,0x400eca,0x40000a]), (0x40022a,[0x4006a7,0x40008a]), (0x40022a,[0x4006f7,0x40008a]), (0x40022a,[0x4008d6,0x40008a]),
  (0x40022a,[0x403a28,0x400020,0x400eca,0x40000a]), (0x40022d,[0x4006a7,0x40008a]), (0x40022d,[0x4006f7,0x40008a]), (0x40022d,[0x4008d6,0x40008a]),
  (0x40022d,[0x403a28,0x400020,0x400eca,0x40000a]), (0x400232,[0x4006a7,0x40008a]), (0x400232,[0x4006f7,0x40008a]), (0x400232,[0x4008d6,0x40008a]),
  (0x400232,[0x403a28,0x400020,0x400eca,0x40000a]), (0x400234,[0x4006a7,0x40008a]), (0x400234,[0x4006f7,0x40008a]), (0x400234,[0x4008d6,0x40008a]),
  (0x400234,[0x403a28,0x400020,0x400eca,0x40000a]), (0x400260,[0x400643,0x40008a]), (0x400260,[0x4039c2,0x400020,0x400eca,0x40000a]), (0x400262,[0x400643,0x40008a]),
  (0x400262,[0x4039c2,0x400020,0x400eca,0x40000a]), (0x400265,[0x400643,0x40008a]), (0x400265,[0x4039c2,0x400020,0x400eca,0x40000a]), (0x400268,[0x400643,0x40008a]),
  (0x400268,[0x4039c2,0x400020,0x400eca,0x40000a]), (0x40026b,[0x400643,0x40008a]), (0x40026b,[0x4039c2,0x400020,0x400eca,0x40000a]), (0x400270,[0x400643,0x40008a]),
  (0x400270,[0x4039c2,0x400020,0x400eca,0x40000a]), (0x400272,[0x400643,0x40008a]), (0x400272,[0x4039c2,0x400020,0x400eca,0x40000a]), (0x400280,[0x400623,0x40008a]),
  (0x400280,[0x40399c,0x400020,0x400eca,0x40000a]), (0x400285,[0x400623,0x40008a]), (0x400285,[0x40399c,0x400020,0x400eca,0x40000a]), (0x400287,[0x400623,0x40008a]),
  (0x400287,[0x40399c,0x400020,0x400eca,0x40000a]), (0x40028a,[0x400623,0x40008a]), (0x40028a,[0x40399c,0x400020,0x400eca,0x40000a]), (0x40028d,[0x400623,0x40008a]),
  (0x40028d,[0x40399c,0x400020,0x400eca,0x40000a]), (0x400290,[0x400623,0x40008a]), (0x400290,[0x40399c,0x400020,0x400eca,0x40000a]), (0x400295,[0x400623,0x40008a]),
  (0x400295,[0x40399c,0x400020,0x400eca,0x40000a]), (0x400297,[0x400623,0x40008a]), (0x400297,[0x40399c,0x400020,0x400eca,0x40000a]), (0x400330,[0x400951,0x40008a]),
  (0x400333,[0x400951,0x40008a]), (0x400336,[0x400951,0x40008a]), (0x400339,[0x400951,0x40008a]), (0x40033e,[0x400951,0x40008a]),
  (0x400341,[0x400951,0x40008a]), (0x400344,[0x400951,0x40008a]), (0x400349,[0x400951,0x40008a]), (0x40034b,[0x400951,0x40008a]),
  (0x4003d0,[0x4008c9,0x40008a]), (0x4003d0,[0x400900,0x40008a]), (0x4003d7,[0x4008c9,0x40008a]), (0x4003d7,[0x400900,0x40008a]),
  (0x4003dc,[0x4008c9,0x40008a]), (0x4003dc,[0x400900,0x40008a]), (0x4003e1,[0x4008c9,0x40008a]), (0x4003e1,[0x400900,0x40008a]),
  (0x4003e6,[0x4008c9,0x40008a]), (0x4003e6,[0x400900,0x40008a]), (0x4003e8,[0x4008c9,0x40008a]), (0x4003e8,[0x400900,0x40008a]),
  (0x4005f0,[0x40008a]), (0x4005f7,[0x40008a]), (0x4005fd,[0x40008a]), (0x4005fe,[0x40008a]),
  (0x400600,[0x40008a]), (0x400602,[0x40008a]), (0x400603,[0x40008a]), (0x400607,[0x40008a]),
  (0x40060e,[0x40008a]), (0x400614,[0x40008a]), (0x40061b,[0x40008a]), (0x40061e,[0x40008a]),
  (0x400620,[0x40008a]), (0x400623,[0x40008a]), (0x400628,[0x40008a]), (0x400633,[0x40008a]),
  (0x40063b,[0x40008a]), (0x400640,[0x40008a]), (0x400643,[0x40008a]), (0x400648,[0x40008a]),
  (0x40064d,[0x40008a]), (0x400653,[0x40008a]), (0x400656,[0x40008a]), (0x40065d,[0x40008a]),
  (0x400660,[0x40008a]), (0x400664,[0x40008a]), (0x400666,[0x40008a]), (0x400669,[0x40008a]),
  (0x40066c,[0x40008a]), (0x40066e,[0x40008a]), (0x400674,[0x40008a]), (0x400676,[0x40008a]),
  (0x40067a,[0x40008a]), (0x400680,[0x40008a]), (0x400683,[0x40008a]), (0x400687,[0x40008a]),
  (0x400689,[0x40008a]), (0x400690,[0x40008a]), (0x400694,[0x40008a]), (0x400696,[0x40008a]),
  (0x400699,[0x40008a]), (0x40069f,[0x40008a]), (0x4006a2,[0x40008a]), (0x4006a5,[0x40008a]),
  (0x4006a7,[0x40008a]), (0x4006ac,[0x40008a]), (0x4006af,[0x40008a]), (0x4006c0,[0x40008a]),
  (0x4006c4,[0x40008a]), (0x4006c6,[0x40008a]), (0x4006c9,[0x40008a]), (0x4006cd,[0x40008a]),
  (0x4006cf,[0x40008a]), (0x4006d1,[0x40008a]), (0x4006d8,[0x40008a]), (0x4006dc,[0x40008a]),
  (0x4006df,[0x40008a]), (0x4006e1,[0x40008a]), (0x4006e8,[0x40008a]), (0x4006f2,[0x40008a]),
  (0x4006f5,[0x40008a]), (0x4006f7,[0x40008a]), (0x4006fc,[0x40008a]), (0x400703,[0x40008a]),
  (0x400709,[0x40008a]), (0x400710,[0x40008a]), (0x400717,[0x40008a]), (0x40071e,[0x40008a]),
  (0x400725,[0x40008a]), (0x40072c,[0x40008a]), (0x400733,[0x40008a]), (0x40073a,[0x40008a]),
  (0x400741,[0x40008a]), (0x400748,[0x40008a]), (0x40074f,[0x40008a]), (0x400756,[0x40008a]),
  (0x40075d,[0x40008a]), (0x400764,[0x40008a]), (0x40076b,[0x40008a]), (0x400772,[0x40008a]),
  (0x400779,[0x40008a]), (0x400780,[0x40008a]), (0x400787,[0x40008a]), (0x40078e,[0x40008a]),
  (0x400795,[0x40008a]), (0x40079c,[0x40008a]), (0x4007a3,[0x40008a]), (0x4007aa,[0x40008a]),
  (0x4007b1,[0x40008a]), (0x4007b8,[0x40008a]), (0x4007bf,[0x40008a]), (0x4007c6,[0x40008a]),
  (0x4007cd,[0x40008a]), (0x4007d4,[0x40008a]), (0x4007db,[0x40008a]), (0x4007e2,[0x40008a]),
  (0x4007e9,[0x40008a]), (0x4007f0,[0x40008a]), (0x4007f7,[0x40008a]), (0x4007fe,[0x40008a]),
  (0x400805,[0x40008a]), (0x40080c,[0x40008a]), (0x400813,[0x40008a]), (0x40081a,[0x40008a]),
  (0x400821,[0x40008a]), (0x400828,[0x40008a]), (0x40082f,[0x40008a]), (0x400836,[0x40008a]),
  (0x40083d,[0x40008a]), (0x400844,[0x40008a]), (0x40084b,[0x40008a]), (0x400852,[0x40008a]),
  (0x400859,[0x40008a]), (0x400860,[0x40008a]), (0x400867,[0x40008a]), (0x40086e,[0x40008a]),
  (0x400875,[0x40008a]), (0x40087c,[0x40008a]), (0x400883,[0x40008a]), (0x40088a,[0x40008a]),
  (0x400891,[0x40008a]), (0x400898,[0x40008a]), (0x40089f,[0x40008a]), (0x4008a6,[0x40008a]),
  (0x4008ad,[0x40008a]), (0x4008b4,[0x40008a]), (0x4008bb,[0x40008a]), (0x4008c2,[0x40008a]),
  (0x4008c9,[0x40008a]), (0x4008ce,[0x40008a]), (0x4008d1,[0x40008a]), (0x4008d3,[0x40008a]),
  (0x4008d6,[0x40008a]), (0x4008db,[0x40008a]), (0x4008df,[0x40008a]), (0x4008e0,[0x40008a]),
  (0x4008e2,[0x40008a]), (0x4008e4,[0x40008a]), (0x4008e5,[0x40008a]), (0x4008e6,[0x40008a]),
  (0x4008eb,[0x40008a]), (0x4008f0,[0x40008a]), (0x400900,[0x40008a]), (0x400905,[0x40008a]),
  (0x400908,[0x40008a]), (0x40090a,[0x40008a]), (0x40090e,[0x40008a]), (0x400910,[0x40008a]),
  (0x400920,[0x40008a]), (0x400923,[0x40008a]), (0x400925,[0x40008a]), (0x40092e,[0x40008a]),
  (0x400937,[0x40008a]), (0x400940,[0x40008a]), (0x400949,[0x40008a]), (0x40094b,[0x40008a]),
  (0x40094e,[0x40008a]), (0x400951,[0x40008a]), (0x400956,[0x40008a]), (0x40095a,[0x40008a]),
  (0x40095c,[0x40008a]), (0x400961,[0x40008a]), (0x400966,[0x40008a]), (0x40096b,[0x40008a]),
  (0x400970,[0x40008a]), (0x4009a6,[0x40000a]), (0x4009aa,[0x40000a]), (0x4009ab,[0x40000a]),
  (0x4009ad,[0x40000a]), (0x4009af,[0x40000a]), (0x4009b1,[0x40000a]), (0x4009b3,[0x40000a]),
  (0x4009b4,[0x40000a]), (0x400ecf,[0x40000a]), (0x400ed2,[0x40000a]), (0x40398d,[0x400020,0x400eca,0x40000a]),
  (0x403994,[0x400020,0x400eca,0x40000a]), (0x403997,[0x400020,0x400eca,0x40000a]), (0x403999,[0x400020,0x400eca,0x40000a]), (0x40399c,[0x400020,0x400eca,0x40000a]),
  (0x4039a1,[0x400020,0x400eca,0x40000a]), (0x4039ac,[0x400020,0x400eca,0x40000a]), (0x4039b7,[0x400020,0x400eca,0x40000a]), (0x4039bf,[0x400020,0x400eca,0x40000a]),
  (0x4039c2,[0x400020,0x400eca,0x40000a]), (0x4039c7,[0x400020,0x400eca,0x40000a]), (0x4039ce,[0x400020,0x400eca,0x40000a]), (0x4039d4,[0x400020,0x400eca,0x40000a]),
  (0x4039da,[0x400020,0x400eca,0x40000a]), (0x4039dd,[0x400020,0x400eca,0x40000a]), (0x4039e0,[0x400020,0x400eca,0x40000a]), (0x4039e4,[0x400020,0x400eca,0x40000a]),
  (0x4039e6,[0x400020,0x400eca,0x40000a]), (0x4039e9,[0x400020,0x400eca,0x40000a]), (0x4039ec,[0x400020,0x400eca,0x40000a]), (0x4039ee,[0x400020,0x400eca,0x40000a]),
  (0x4039f1,[0x400020,0x400eca,0x40000a]), (0x4039f3,[0x400020,0x400eca,0x40000a]), (0x4039f7,[0x400020,0x400eca,0x40000a]), (0x403a00,[0x400020,0x400eca,0x40000a]),
  (0x403a03,[0x400020,0x400eca,0x40000a]), (0x403a07,[0x400020,0x400eca,0x40000a]), (0x403a0d,[0x400020,0x400eca,0x40000a]), (0x403a11,[0x400020,0x400eca,0x40000a]),
  (0x403a15,[0x400020,0x400eca,0x40000a]), (0x403a17,[0x400020,0x400eca,0x40000a]), (0x403a1a,[0x400020,0x400eca,0x40000a]), (0x403a20,[0x400020,0x400eca,0x40000a]),
  (0x403a23,[0x400020,0x400eca,0x40000a]), (0x403a26,[0x400020,0x400eca,0x40000a]), (0x403a28,[0x400020,0x400eca,0x40000a]), (0x403a2d,[0x400020,0x400eca,0x40000a]),
  (0x403a30,[0x400020,0x400eca,0x40000a]), (0x403a40,[0x400020,0x400eca,0x40000a]), (0x403a44,[0x400020,0x400eca,0x40000a]), (0x403a46,[0x400020,0x400eca,0x40000a]),
  (0x403a49,[0x400020,0x400eca,0x40000a]), (0x403a4d,[0x400020,0x400eca,0x40000a]), (0x403a4f,[0x400020,0x400eca,0x40000a]), (0x403a54,[0x400020,0x400eca,0x40000a]),
  (0x403a58,[0x400020,0x400eca,0x40000a]), (0x403a5c,[0x400020,0x400eca,0x40000a]), (0x403a5f,[0x400020,0x400eca,0x40000a]), (0x4057dd,[0x400020,0x400eca,0x40000a]),
  (0x4057e4,[0x400020,0x400eca,0x40000a]), (0x4057eb,[0x400020,0x400eca,0x40000a]), (0x4057ec,[0x400020,0x400eca,0x40000a]), (0x4057ee,[0x400020,0x400eca,0x40000a]),
  (0x4057f0,[0x400020,0x400eca,0x40000a]), (0x4057f2,[0x400020,0x400eca,0x40000a]), (0x4057f4,[0x400020,0x400eca,0x40000a]), (0x4057f5,[0x400020,0x400eca,0x40000a])]

/-- The CALL sites of the live frames, innermost first. -/
def chainOf (cs : List CallFrame) : List Nat := cs.map fun f => f.edge.before.RIP.toNat

/-- PID 1's position is listed, or it is at `gate_stop`, whose step retires every frame. -/
def CleanupAllowed (cs : List CallFrame) (pc : BitVec 64) : Prop :=
  pc.toNat = 0x400083 ∨ (pc.toNat, chainOf cs) ∈ cleanupTable

/-- The PCs at which `enterSite` names a site. -/
def siteStops : List Nat :=
  ReleasePC.failHeaders ++ [ReleasePC.readFrame, ReleasePC.attest, ReleasePC.document,
    ReleasePC.load, ReleasePC.weights, ReleasePC.ready, ReleasePC.readyAES, ReleasePC.requestOrEnd,
    ReleasePC.launch, ReleasePC.fork, ReleasePC.noChild, ReleasePC.clock, ReleasePC.replySeal,
    ReleasePC.replyAES, ReleasePC.launchReturn, ReleasePC.cleanup, ReleasePC.overflowCleanup]

def okAt (dst : Nat) (ch : List Nat) : Bool :=
  siteStops.contains dst || cleanupTable.contains (dst, ch)

/-- The chain after an ordinary non-CALL, non-RET step. -/
def keptChain (se : StackEffect) (ch : List Nat) : Option (List Nat) :=
  match se with
  | .keep | .add _ | .setConst _ | .fromR12 => some ch
  | .retireConst _ => some []
  | _ => none

def stepOk (pc : Nat) (ch : List Nat) : StepKind → Bool
  | .sys => gateKeepsFrames pc && cleanupTable.contains (pc + 2, ch)
  | .ord se np =>
    match np with
    | .fall d => (keptChain se ch).any fun c => okAt d.toNat c
    | .branch t f => (keptChain se ch).any fun c =>
        if pc == 0x400ed2 then okAt 0x4009a6 c else okAt t.toNat c && f.all fun x => okAt x.toNat c
    | .rep f => (keptChain se ch).any fun c => okAt pc c && okAt f.toNat c
    | .callDirect t | .callIndirect t =>
        (match se with | .callPush _ => true | _ => false) && okAt t.toNat (pc :: ch)
    | .ret => se == .retPop &&
        match ch with
        | c :: rest => match gateCallLength c with
          | some n => okAt (c + n) rest
          | none => false
        | [] => false
    | .switch _ => false

noncomputable def cleanupSpecs : List (Σ' q : BitVec 64 × StepKind, StepSpec q.1 q.2) := [
  ⟨(0x40000f, (.ord .keep (.branch 0x400083 none))), ProvableZdr.Gate.Proof.Census.F400000.step40000f⟩,
  ⟨(0x400025, (.ord .fromR12 (.fall 0x400028))), ProvableZdr.Gate.Proof.Census.F400014.step400025⟩,
  ⟨(0x400028, (.ord (.add 0x8) (.fall 0x40002a))), ProvableZdr.Gate.Proof.Census.F400014.step400028⟩,
  ⟨(0x40002a, (.ord .keep (.fall 0x40002d))), ProvableZdr.Gate.Proof.Census.F400014.step40002a⟩,
  ⟨(0x40002d, (.ord .keep (.fall 0x400034))), ProvableZdr.Gate.Proof.Census.F400014.step40002d⟩,
  ⟨(0x400034, (.ord .keep (.fall 0x400039))), ProvableZdr.Gate.Proof.Census.F400014.step400034⟩,
  ⟨(0x400039, (.ord .keep (.fall 0x40003b))), ProvableZdr.Gate.Proof.Census.F400014.step400039⟩,
  ⟨(0x40003b, (.ord .keep (.rep 0x40003e))), ProvableZdr.Gate.Proof.Census.SpecialRows.step40003b⟩,
  ⟨(0x40003e, (.ord (.callPush 5) (.callDirect 0x400047))), ProvableZdr.Gate.Proof.Census.F400014.step40003e⟩,
  ⟨(0x400043, (.ord .keep (.fall 0x400046))), ProvableZdr.Gate.Proof.Census.F400014.step400043⟩,
  ⟨(0x400046, (.ord .retPop .ret)), ProvableZdr.Gate.Proof.Census.F400014.step400046⟩,
  ⟨(0x400047, (.ord .keep (.fall 0x400049))), ProvableZdr.Gate.Proof.Census.F400047.step400047⟩,
  ⟨(0x400049, (.ord .keep (.fall 0x400050))), ProvableZdr.Gate.Proof.Census.F400047.step400049⟩,
  ⟨(0x400050, (.ord .keep (.fall 0x400057))), ProvableZdr.Gate.Proof.Census.F400047.step400050⟩,
  ⟨(0x400057, (.ord .keep (.fall 0x40005a))), ProvableZdr.Gate.Proof.Census.F400047.step400057⟩,
  ⟨(0x40005a, (.ord .keep (.rep 0x40005c))), ProvableZdr.Gate.Proof.Census.SpecialRows.step40005a⟩,
  ⟨(0x40005c, (.ord .keep (.fall 0x400063))), ProvableZdr.Gate.Proof.Census.F400047.step40005c⟩,
  ⟨(0x400063, (.ord .keep (.fall 0x40006a))), ProvableZdr.Gate.Proof.Census.F400047.step400063⟩,
  ⟨(0x40006a, (.ord .keep (.fall 0x40006d))), ProvableZdr.Gate.Proof.Census.F400047.step40006a⟩,
  ⟨(0x40006d, (.ord .keep (.rep 0x40006f))), ProvableZdr.Gate.Proof.Census.SpecialRows.step40006d⟩,
  ⟨(0x40006f, (.ord .keep (.fall 0x400076))), ProvableZdr.Gate.Proof.Census.F400047.step40006f⟩,
  ⟨(0x400076, (.ord .keep (.fall 0x40007d))), ProvableZdr.Gate.Proof.Census.F400047.step400076⟩,
  ⟨(0x40007d, (.ord .keep (.fall 0x400080))), ProvableZdr.Gate.Proof.Census.F400047.step40007d⟩,
  ⟨(0x400080, (.ord .keep (.rep 0x400082))), ProvableZdr.Gate.Proof.Census.SpecialRows.step400080⟩,
  ⟨(0x400082, (.ord .retPop .ret)), ProvableZdr.Gate.Proof.Census.F400047.step400082⟩,
  ⟨(0x40008a, (.ord (.callPush 5) (.callDirect 0x4005f0))), ProvableZdr.Gate.Proof.Census.F400083.step40008a⟩,
  ⟨(0x40008f, (.ord (.callPush 5) (.callDirect 0x400047))), ProvableZdr.Gate.Proof.Census.F400083.step40008f⟩,
  ⟨(0x400094, (.ord .keep (.fall 0x400096))), ProvableZdr.Gate.Proof.Census.F400083.step400094⟩,
  ⟨(0x400096, (.ord .keep (.fall 0x40009d))), ProvableZdr.Gate.Proof.Census.F400083.step400096⟩,
  ⟨(0x40009d, (.ord .keep (.fall 0x4000a4))), ProvableZdr.Gate.Proof.Census.F400083.step40009d⟩,
  ⟨(0x4000a4, (.ord .keep (.fall 0x4000a7))), ProvableZdr.Gate.Proof.Census.F400083.step4000a4⟩,
  ⟨(0x4000a7, (.ord .keep (.rep 0x4000a9))), ProvableZdr.Gate.Proof.Census.SpecialRows.step4000a7⟩,
  ⟨(0x4000a9, (.ord .keep (.fall 0x4000ae))), ProvableZdr.Gate.Proof.Census.F400083.step4000a9⟩,
  ⟨(0x4000ae, .sys), ProvableZdr.Gate.Proof.Census.F400083.step4000ae⟩,
  ⟨(0x4000b0, (.ord .keep (.branch 0x4000a9 none))), ProvableZdr.Gate.Proof.Census.F400083.step4000b0⟩,
  ⟨(0x400220, (.ord .keep (.fall 0x400222))), ProvableZdr.Gate.Proof.Census.F400220.step400220⟩,
  ⟨(0x400222, (.ord .keep (.fall 0x400224))), ProvableZdr.Gate.Proof.Census.F400220.step400222⟩,
  ⟨(0x400224, (.ord .keep (.fall 0x400227))), ProvableZdr.Gate.Proof.Census.F400220.step400224⟩,
  ⟨(0x400227, (.ord .keep (.fall 0x40022a))), ProvableZdr.Gate.Proof.Census.F400220.step400227⟩,
  ⟨(0x40022a, (.ord .keep (.fall 0x40022d))), ProvableZdr.Gate.Proof.Census.F400220.step40022a⟩,
  ⟨(0x40022d, (.ord .keep (.fall 0x400232))), ProvableZdr.Gate.Proof.Census.F400220.step40022d⟩,
  ⟨(0x400232, .sys), ProvableZdr.Gate.Proof.Census.F400220.step400232⟩,
  ⟨(0x400234, (.ord .retPop .ret)), ProvableZdr.Gate.Proof.Census.F400220.step400234⟩,
  ⟨(0x400260, (.ord .keep (.fall 0x400262))), ProvableZdr.Gate.Proof.Census.F400260.step400260⟩,
  ⟨(0x400262, (.ord .keep (.fall 0x400265))), ProvableZdr.Gate.Proof.Census.F400260.step400262⟩,
  ⟨(0x400265, (.ord .keep (.fall 0x400268))), ProvableZdr.Gate.Proof.Census.F400260.step400265⟩,
  ⟨(0x400268, (.ord .keep (.fall 0x40026b))), ProvableZdr.Gate.Proof.Census.F400260.step400268⟩,
  ⟨(0x40026b, (.ord .keep (.fall 0x400270))), ProvableZdr.Gate.Proof.Census.F400260.step40026b⟩,
  ⟨(0x400270, .sys), ProvableZdr.Gate.Proof.Census.F400260.step400270⟩,
  ⟨(0x400272, (.ord .retPop .ret)), ProvableZdr.Gate.Proof.Census.F400260.step400272⟩,
  ⟨(0x400280, (.ord .keep (.fall 0x400285))), ProvableZdr.Gate.Proof.Census.F400280.step400280⟩,
  ⟨(0x400285, (.ord .keep (.fall 0x400287))), ProvableZdr.Gate.Proof.Census.F400280.step400285⟩,
  ⟨(0x400287, (.ord .keep (.fall 0x40028a))), ProvableZdr.Gate.Proof.Census.F400280.step400287⟩,
  ⟨(0x40028a, (.ord .keep (.fall 0x40028d))), ProvableZdr.Gate.Proof.Census.F400280.step40028a⟩,
  ⟨(0x40028d, (.ord .keep (.fall 0x400290))), ProvableZdr.Gate.Proof.Census.F400280.step40028d⟩,
  ⟨(0x400290, (.ord .keep (.fall 0x400295))), ProvableZdr.Gate.Proof.Census.F400280.step400290⟩,
  ⟨(0x400295, .sys), ProvableZdr.Gate.Proof.Census.F400280.step400295⟩,
  ⟨(0x400297, (.ord .retPop .ret)), ProvableZdr.Gate.Proof.Census.F400280.step400297⟩,
  ⟨(0x400330, (.ord .keep (.fall 0x400333))), ProvableZdr.Gate.Proof.Census.F400330.step400330⟩,
  ⟨(0x400333, (.ord .keep (.fall 0x400336))), ProvableZdr.Gate.Proof.Census.F400330.step400333⟩,
  ⟨(0x400336, (.ord .keep (.fall 0x400339))), ProvableZdr.Gate.Proof.Census.F400330.step400336⟩,
  ⟨(0x400339, (.ord .keep (.fall 0x40033e))), ProvableZdr.Gate.Proof.Census.F400330.step400339⟩,
  ⟨(0x40033e, (.ord .keep (.fall 0x400341))), ProvableZdr.Gate.Proof.Census.F400330.step40033e⟩,
  ⟨(0x400341, (.ord .keep (.fall 0x400344))), ProvableZdr.Gate.Proof.Census.F400330.step400341⟩,
  ⟨(0x400344, (.ord .keep (.fall 0x400349))), ProvableZdr.Gate.Proof.Census.F400330.step400344⟩,
  ⟨(0x400349, .sys), ProvableZdr.Gate.Proof.Census.F400330.step400349⟩,
  ⟨(0x40034b, (.ord .retPop .ret)), ProvableZdr.Gate.Proof.Census.F400330.step40034b⟩,
  ⟨(0x4003d0, (.ord .keep (.fall 0x4003d7))), ProvableZdr.Gate.Proof.Census.F4003d0.step4003d0⟩,
  ⟨(0x4003d7, (.ord .keep (.fall 0x4003dc))), ProvableZdr.Gate.Proof.Census.F4003d0.step4003d7⟩,
  ⟨(0x4003dc, (.ord .keep (.fall 0x4003e1))), ProvableZdr.Gate.Proof.Census.F4003d0.step4003dc⟩,
  ⟨(0x4003e1, (.ord .keep (.fall 0x4003e6))), ProvableZdr.Gate.Proof.Census.F4003d0.step4003e1⟩,
  ⟨(0x4003e6, .sys), ProvableZdr.Gate.Proof.Census.F4003d0.step4003e6⟩,
  ⟨(0x4003e8, (.ord .retPop .ret)), ProvableZdr.Gate.Proof.Census.F4003d0.step4003e8⟩,
  ⟨(0x4005f0, (.ord .keep (.fall 0x4005f7))), ProvableZdr.Gate.Proof.Census.F4005f0.step4005f0⟩,
  ⟨(0x4005f7, (.ord .keep (.branch 0x4008e5 (some 0x4005fd)))), ProvableZdr.Gate.Proof.Census.F4005f0.step4005f7⟩,
  ⟨(0x4005fd, (.ord (.add 0xfffffffffffffff8) (.fall 0x4005fe))), ProvableZdr.Gate.Proof.Census.F4005f0.step4005fd⟩,
  ⟨(0x4005fe, (.ord (.add 0xfffffffffffffff8) (.fall 0x400600))), ProvableZdr.Gate.Proof.Census.F4005f0.step4005fe⟩,
  ⟨(0x400600, (.ord (.add 0xfffffffffffffff8) (.fall 0x400602))), ProvableZdr.Gate.Proof.Census.F4005f0.step400600⟩,
  ⟨(0x400602, (.ord (.add 0xfffffffffffffff8) (.fall 0x400603))), ProvableZdr.Gate.Proof.Census.F4005f0.step400602⟩,
  ⟨(0x400603, (.ord (.add 0xffffffffffffffd8) (.fall 0x400607))), ProvableZdr.Gate.Proof.Census.F4005f0.step400603⟩,
  ⟨(0x400607, (.ord .keep (.fall 0x40060e))), ProvableZdr.Gate.Proof.Census.F4005f0.step400607⟩,
  ⟨(0x40060e, (.ord .keep (.branch 0x4008c9 (some 0x400614)))), ProvableZdr.Gate.Proof.Census.F4005f0.step40060e⟩,
  ⟨(0x400614, (.ord .keep (.fall 0x40061b))), ProvableZdr.Gate.Proof.Census.F4005f0.step400614⟩,
  ⟨(0x40061b, (.ord .keep (.fall 0x40061e))), ProvableZdr.Gate.Proof.Census.F4005f0.step40061b⟩,
  ⟨(0x40061e, (.ord .keep (.branch 0x400648 (some 0x400620)))), ProvableZdr.Gate.Proof.Census.F4005f0.step40061e⟩,
  ⟨(0x400620, (.ord .keep (.fall 0x400623))), ProvableZdr.Gate.Proof.Census.F4005f0.step400620⟩,
  ⟨(0x400623, (.ord (.callPush 5) (.callDirect 0x400280))), ProvableZdr.Gate.Proof.Census.F4005f0.step400623⟩,
  ⟨(0x400628, (.ord .keep (.fall 0x400633))), ProvableZdr.Gate.Proof.Census.F4005f0.step400628⟩,
  ⟨(0x400633, (.ord .keep (.fall 0x40063b))), ProvableZdr.Gate.Proof.Census.F4005f0.step400633⟩,
  ⟨(0x40063b, (.ord .keep (.fall 0x400640))), ProvableZdr.Gate.Proof.Census.F4005f0.step40063b⟩,
  ⟨(0x400640, (.ord .keep (.fall 0x400643))), ProvableZdr.Gate.Proof.Census.F4005f0.step400640⟩,
  ⟨(0x400643, (.ord (.callPush 5) (.callDirect 0x400260))), ProvableZdr.Gate.Proof.Census.F4005f0.step400643⟩,
  ⟨(0x400648, (.ord .keep (.fall 0x40064d))), ProvableZdr.Gate.Proof.Census.F4005f0.step400648⟩,
  ⟨(0x40064d, (.ord .keep (.fall 0x400653))), ProvableZdr.Gate.Proof.Census.F4005f0.step40064d⟩,
  ⟨(0x400653, (.ord .keep (.fall 0x400656))), ProvableZdr.Gate.Proof.Census.F4005f0.step400653⟩,
  ⟨(0x400656, (.ord .keep (.fall 0x40065d))), ProvableZdr.Gate.Proof.Census.F4005f0.step400656⟩,
  ⟨(0x40065d, (.ord .keep (.fall 0x400660))), ProvableZdr.Gate.Proof.Census.F4005f0.step40065d⟩,
  ⟨(0x400660, (.ord .keep (.fall 0x400664))), ProvableZdr.Gate.Proof.Census.F4005f0.step400660⟩,
  ⟨(0x400664, (.ord .keep (.branch 0x400680 (some 0x400666)))), ProvableZdr.Gate.Proof.Census.F4005f0.step400664⟩,
  ⟨(0x400666, (.ord .keep (.fall 0x400669))), ProvableZdr.Gate.Proof.Census.F4005f0.step400666⟩,
  ⟨(0x400669, (.ord .keep (.fall 0x40066c))), ProvableZdr.Gate.Proof.Census.F4005f0.step400669⟩,
  ⟨(0x40066c, (.ord .keep (.branch 0x4006c0 (some 0x40066e)))), ProvableZdr.Gate.Proof.Census.F4005f0.step40066c⟩,
  ⟨(0x40066e, (.ord .keep (.fall 0x400674))), ProvableZdr.Gate.Proof.Census.F4005f0.step40066e⟩,
  ⟨(0x400674, (.ord .keep (.branch 0x4006c0 (some 0x400676)))), ProvableZdr.Gate.Proof.Census.F4005f0.step400674⟩,
  ⟨(0x400676, (.ord .keep (.fall 0x40067a))), ProvableZdr.Gate.Proof.Census.F4005f0.step400676⟩,
  ⟨(0x40067a, (.ord .keep (.branch 0x400696 none))), ProvableZdr.Gate.Proof.Census.F4005f0.step40067a⟩,
  ⟨(0x400680, (.ord .keep (.fall 0x400683))), ProvableZdr.Gate.Proof.Census.F4005f0.step400680⟩,
  ⟨(0x400683, (.ord .keep (.fall 0x400687))), ProvableZdr.Gate.Proof.Census.F4005f0.step400683⟩,
  ⟨(0x400687, (.ord .keep (.branch 0x4006e1 (some 0x400689)))), ProvableZdr.Gate.Proof.Census.F4005f0.step400687⟩,
  ⟨(0x400689, (.ord .keep (.fall 0x400690))), ProvableZdr.Gate.Proof.Census.F4005f0.step400689⟩,
  ⟨(0x400690, (.ord .keep (.fall 0x400694))), ProvableZdr.Gate.Proof.Census.F4005f0.step400690⟩,
  ⟨(0x400694, (.ord .keep (.fall 0x400696))), ProvableZdr.Gate.Proof.Census.F4005f0.step400694⟩,
  ⟨(0x400696, (.ord .keep (.fall 0x400699))), ProvableZdr.Gate.Proof.Census.F4005f0.step400696⟩,
  ⟨(0x400699, (.ord .keep (.fall 0x40069f))), ProvableZdr.Gate.Proof.Census.F4005f0.step400699⟩,
  ⟨(0x40069f, (.ord .keep (.fall 0x4006a2))), ProvableZdr.Gate.Proof.Census.F4005f0.step40069f⟩,
  ⟨(0x4006a2, (.ord .keep (.fall 0x4006a5))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006a2⟩,
  ⟨(0x4006a5, (.ord .keep (.branch 0x400660 (some 0x4006a7)))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006a5⟩,
  ⟨(0x4006a7, (.ord (.callPush 5) (.callDirect 0x400220))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006a7⟩,
  ⟨(0x4006ac, (.ord .keep (.fall 0x4006af))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006ac⟩,
  ⟨(0x4006af, (.ord .keep (.branch 0x400660 none))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006af⟩,
  ⟨(0x4006c0, (.ord .keep (.fall 0x4006c4))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006c0⟩,
  ⟨(0x4006c4, (.ord .keep (.branch 0x4006d1 (some 0x4006c6)))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006c4⟩,
  ⟨(0x4006c6, (.ord .keep (.fall 0x4006c9))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006c6⟩,
  ⟨(0x4006c9, (.ord .keep (.fall 0x4006cd))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006c9⟩,
  ⟨(0x4006cd, (.ord .keep (.branch 0x400689 (some 0x4006cf)))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006cd⟩,
  ⟨(0x4006cf, (.ord .keep (.branch 0x4006e1 none))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006cf⟩,
  ⟨(0x4006d1, (.ord .keep (.fall 0x4006d8))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006d1⟩,
  ⟨(0x4006d8, (.ord .keep (.fall 0x4006dc))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006d8⟩,
  ⟨(0x4006dc, (.ord .keep (.fall 0x4006df))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006dc⟩,
  ⟨(0x4006df, (.ord .keep (.branch 0x400696 none))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006df⟩,
  ⟨(0x4006e1, (.ord .keep (.fall 0x4006e8))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006e1⟩,
  ⟨(0x4006e8, (.ord .keep (.fall 0x4006f2))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006e8⟩,
  ⟨(0x4006f2, (.ord .keep (.fall 0x4006f5))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006f2⟩,
  ⟨(0x4006f5, (.ord .keep (.branch 0x4006fc (some 0x4006f7)))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006f5⟩,
  ⟨(0x4006f7, (.ord (.callPush 5) (.callDirect 0x400220))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006f7⟩,
  ⟨(0x4006fc, (.ord .keep (.fall 0x400703))), ProvableZdr.Gate.Proof.Census.F4005f0.step4006fc⟩,
  ⟨(0x400703, (.ord .keep (.branch 0x4007e9 (some 0x400709)))), ProvableZdr.Gate.Proof.Census.F4005f0.step400703⟩,
  ⟨(0x400709, (.ord .keep (.fall 0x400710))), ProvableZdr.Gate.Proof.Census.F4005f0.step400709⟩,
  ⟨(0x400710, (.ord .keep (.fall 0x400717))), ProvableZdr.Gate.Proof.Census.F4005f0.step400710⟩,
  ⟨(0x400717, (.ord .keep (.fall 0x40071e))), ProvableZdr.Gate.Proof.Census.F4005f0.step400717⟩,
  ⟨(0x40071e, (.ord .keep (.fall 0x400725))), ProvableZdr.Gate.Proof.Census.F4005f0.step40071e⟩,
  ⟨(0x400725, (.ord .keep (.fall 0x40072c))), ProvableZdr.Gate.Proof.Census.F4005f0.step400725⟩,
  ⟨(0x40072c, (.ord .keep (.fall 0x400733))), ProvableZdr.Gate.Proof.Census.F4005f0.step40072c⟩,
  ⟨(0x400733, (.ord .keep (.fall 0x40073a))), ProvableZdr.Gate.Proof.Census.F4005f0.step400733⟩,
  ⟨(0x40073a, (.ord .keep (.fall 0x400741))), ProvableZdr.Gate.Proof.Census.F4005f0.step40073a⟩,
  ⟨(0x400741, (.ord .keep (.fall 0x400748))), ProvableZdr.Gate.Proof.Census.F4005f0.step400741⟩,
  ⟨(0x400748, (.ord .keep (.fall 0x40074f))), ProvableZdr.Gate.Proof.Census.F4005f0.step400748⟩,
  ⟨(0x40074f, (.ord .keep (.fall 0x400756))), ProvableZdr.Gate.Proof.Census.F4005f0.step40074f⟩,
  ⟨(0x400756, (.ord .keep (.fall 0x40075d))), ProvableZdr.Gate.Proof.Census.F4005f0.step400756⟩,
  ⟨(0x40075d, (.ord .keep (.fall 0x400764))), ProvableZdr.Gate.Proof.Census.F4005f0.step40075d⟩,
  ⟨(0x400764, (.ord .keep (.fall 0x40076b))), ProvableZdr.Gate.Proof.Census.F4005f0.step400764⟩,
  ⟨(0x40076b, (.ord .keep (.fall 0x400772))), ProvableZdr.Gate.Proof.Census.F4005f0.step40076b⟩,
  ⟨(0x400772, (.ord .keep (.fall 0x400779))), ProvableZdr.Gate.Proof.Census.F4005f0.step400772⟩,
  ⟨(0x400779, (.ord .keep (.fall 0x400780))), ProvableZdr.Gate.Proof.Census.F4005f0.step400779⟩,
  ⟨(0x400780, (.ord .keep (.fall 0x400787))), ProvableZdr.Gate.Proof.Census.F4005f0.step400780⟩,
  ⟨(0x400787, (.ord .keep (.fall 0x40078e))), ProvableZdr.Gate.Proof.Census.F4005f0.step400787⟩,
  ⟨(0x40078e, (.ord .keep (.fall 0x400795))), ProvableZdr.Gate.Proof.Census.F4005f0.step40078e⟩,
  ⟨(0x400795, (.ord .keep (.fall 0x40079c))), ProvableZdr.Gate.Proof.Census.F4005f0.step400795⟩,
  ⟨(0x40079c, (.ord .keep (.fall 0x4007a3))), ProvableZdr.Gate.Proof.Census.F4005f0.step40079c⟩,
  ⟨(0x4007a3, (.ord .keep (.fall 0x4007aa))), ProvableZdr.Gate.Proof.Census.F4005f0.step4007a3⟩,
  ⟨(0x4007aa, (.ord .keep (.fall 0x4007b1))), ProvableZdr.Gate.Proof.Census.F4005f0.step4007aa⟩,
  ⟨(0x4007b1, (.ord .keep (.fall 0x4007b8))), ProvableZdr.Gate.Proof.Census.F4005f0.step4007b1⟩,
  ⟨(0x4007b8, (.ord .keep (.fall 0x4007bf))), ProvableZdr.Gate.Proof.Census.F4005f0.step4007b8⟩,
  ⟨(0x4007bf, (.ord .keep (.fall 0x4007c6))), ProvableZdr.Gate.Proof.Census.F4005f0.step4007bf⟩,
  ⟨(0x4007c6, (.ord .keep (.fall 0x4007cd))), ProvableZdr.Gate.Proof.Census.F4005f0.step4007c6⟩,
  ⟨(0x4007cd, (.ord .keep (.fall 0x4007d4))), ProvableZdr.Gate.Proof.Census.F4005f0.step4007cd⟩,
  ⟨(0x4007d4, (.ord .keep (.fall 0x4007db))), ProvableZdr.Gate.Proof.Census.F4005f0.step4007d4⟩,
  ⟨(0x4007db, (.ord .keep (.fall 0x4007e2))), ProvableZdr.Gate.Proof.Census.F4005f0.step4007db⟩,
  ⟨(0x4007e2, (.ord .keep (.fall 0x4007e9))), ProvableZdr.Gate.Proof.Census.F4005f0.step4007e2⟩,
  ⟨(0x4007e9, (.ord .keep (.fall 0x4007f0))), ProvableZdr.Gate.Proof.Census.F4005f0.step4007e9⟩,
  ⟨(0x4007f0, (.ord .keep (.fall 0x4007f7))), ProvableZdr.Gate.Proof.Census.F4005f0.step4007f0⟩,
  ⟨(0x4007f7, (.ord .keep (.fall 0x4007fe))), ProvableZdr.Gate.Proof.Census.F4005f0.step4007f7⟩,
  ⟨(0x4007fe, (.ord .keep (.fall 0x400805))), ProvableZdr.Gate.Proof.Census.F4005f0.step4007fe⟩,
  ⟨(0x400805, (.ord .keep (.fall 0x40080c))), ProvableZdr.Gate.Proof.Census.F4005f0.step400805⟩,
  ⟨(0x40080c, (.ord .keep (.fall 0x400813))), ProvableZdr.Gate.Proof.Census.F4005f0.step40080c⟩,
  ⟨(0x400813, (.ord .keep (.fall 0x40081a))), ProvableZdr.Gate.Proof.Census.F4005f0.step400813⟩,
  ⟨(0x40081a, (.ord .keep (.fall 0x400821))), ProvableZdr.Gate.Proof.Census.F4005f0.step40081a⟩,
  ⟨(0x400821, (.ord .keep (.fall 0x400828))), ProvableZdr.Gate.Proof.Census.F4005f0.step400821⟩,
  ⟨(0x400828, (.ord .keep (.fall 0x40082f))), ProvableZdr.Gate.Proof.Census.F4005f0.step400828⟩,
  ⟨(0x40082f, (.ord .keep (.fall 0x400836))), ProvableZdr.Gate.Proof.Census.F4005f0.step40082f⟩,
  ⟨(0x400836, (.ord .keep (.fall 0x40083d))), ProvableZdr.Gate.Proof.Census.F4005f0.step400836⟩,
  ⟨(0x40083d, (.ord .keep (.fall 0x400844))), ProvableZdr.Gate.Proof.Census.F4005f0.step40083d⟩,
  ⟨(0x400844, (.ord .keep (.fall 0x40084b))), ProvableZdr.Gate.Proof.Census.F4005f0.step400844⟩,
  ⟨(0x40084b, (.ord .keep (.fall 0x400852))), ProvableZdr.Gate.Proof.Census.F4005f0.step40084b⟩,
  ⟨(0x400852, (.ord .keep (.fall 0x400859))), ProvableZdr.Gate.Proof.Census.F4005f0.step400852⟩,
  ⟨(0x400859, (.ord .keep (.fall 0x400860))), ProvableZdr.Gate.Proof.Census.F4005f0.step400859⟩,
  ⟨(0x400860, (.ord .keep (.fall 0x400867))), ProvableZdr.Gate.Proof.Census.F4005f0.step400860⟩,
  ⟨(0x400867, (.ord .keep (.fall 0x40086e))), ProvableZdr.Gate.Proof.Census.F4005f0.step400867⟩,
  ⟨(0x40086e, (.ord .keep (.fall 0x400875))), ProvableZdr.Gate.Proof.Census.F4005f0.step40086e⟩,
  ⟨(0x400875, (.ord .keep (.fall 0x40087c))), ProvableZdr.Gate.Proof.Census.F4005f0.step400875⟩,
  ⟨(0x40087c, (.ord .keep (.fall 0x400883))), ProvableZdr.Gate.Proof.Census.F4005f0.step40087c⟩,
  ⟨(0x400883, (.ord .keep (.fall 0x40088a))), ProvableZdr.Gate.Proof.Census.F4005f0.step400883⟩,
  ⟨(0x40088a, (.ord .keep (.fall 0x400891))), ProvableZdr.Gate.Proof.Census.F4005f0.step40088a⟩,
  ⟨(0x400891, (.ord .keep (.fall 0x400898))), ProvableZdr.Gate.Proof.Census.F4005f0.step400891⟩,
  ⟨(0x400898, (.ord .keep (.fall 0x40089f))), ProvableZdr.Gate.Proof.Census.F4005f0.step400898⟩,
  ⟨(0x40089f, (.ord .keep (.fall 0x4008a6))), ProvableZdr.Gate.Proof.Census.F4005f0.step40089f⟩,
  ⟨(0x4008a6, (.ord .keep (.fall 0x4008ad))), ProvableZdr.Gate.Proof.Census.F4005f0.step4008a6⟩,
  ⟨(0x4008ad, (.ord .keep (.fall 0x4008b4))), ProvableZdr.Gate.Proof.Census.F4005f0.step4008ad⟩,
  ⟨(0x4008b4, (.ord .keep (.fall 0x4008bb))), ProvableZdr.Gate.Proof.Census.F4005f0.step4008b4⟩,
  ⟨(0x4008bb, (.ord .keep (.fall 0x4008c2))), ProvableZdr.Gate.Proof.Census.F4005f0.step4008bb⟩,
  ⟨(0x4008c2, (.ord .keep (.fall 0x4008c9))), ProvableZdr.Gate.Proof.Census.F4005f0.step4008c2⟩,
  ⟨(0x4008c9, (.ord (.callPush 5) (.callDirect 0x4003d0))), ProvableZdr.Gate.Proof.Census.F4005f0.step4008c9⟩,
  ⟨(0x4008ce, (.ord .keep (.fall 0x4008d1))), ProvableZdr.Gate.Proof.Census.F4005f0.step4008ce⟩,
  ⟨(0x4008d1, (.ord .keep (.branch 0x4008e6 (some 0x4008d3)))), ProvableZdr.Gate.Proof.Census.F4005f0.step4008d1⟩,
  ⟨(0x4008d3, (.ord .keep (.fall 0x4008d6))), ProvableZdr.Gate.Proof.Census.F4005f0.step4008d3⟩,
  ⟨(0x4008d6, (.ord (.callPush 5) (.callDirect 0x400220))), ProvableZdr.Gate.Proof.Census.F4005f0.step4008d6⟩,
  ⟨(0x4008db, (.ord (.add 0x28) (.fall 0x4008df))), ProvableZdr.Gate.Proof.Census.F4005f0.step4008db⟩,
  ⟨(0x4008df, (.ord (.add 0x8) (.fall 0x4008e0))), ProvableZdr.Gate.Proof.Census.F4005f0.step4008df⟩,
  ⟨(0x4008e0, (.ord (.add 0x8) (.fall 0x4008e2))), ProvableZdr.Gate.Proof.Census.F4005f0.step4008e0⟩,
  ⟨(0x4008e2, (.ord (.add 0x8) (.fall 0x4008e4))), ProvableZdr.Gate.Proof.Census.F4005f0.step4008e2⟩,
  ⟨(0x4008e4, (.ord (.add 0x8) (.fall 0x4008e5))), ProvableZdr.Gate.Proof.Census.F4005f0.step4008e4⟩,
  ⟨(0x4008e5, (.ord .retPop .ret)), ProvableZdr.Gate.Proof.Census.F4005f0.step4008e5⟩,
  ⟨(0x4008e6, (.ord .keep (.fall 0x4008eb))), ProvableZdr.Gate.Proof.Census.F4005f0.step4008e6⟩,
  ⟨(0x4008eb, (.ord .keep (.fall 0x4008f0))), ProvableZdr.Gate.Proof.Census.F4005f0.step4008eb⟩,
  ⟨(0x4008f0, (.ord .keep (.branch 0x40090a none))), ProvableZdr.Gate.Proof.Census.F4005f0.step4008f0⟩,
  ⟨(0x400900, (.ord (.callPush 5) (.callDirect 0x4003d0))), ProvableZdr.Gate.Proof.Census.F4005f0.step400900⟩,
  ⟨(0x400905, (.ord .keep (.fall 0x400908))), ProvableZdr.Gate.Proof.Census.F4005f0.step400905⟩,
  ⟨(0x400908, (.ord .keep (.branch 0x4008d3 (some 0x40090a)))), ProvableZdr.Gate.Proof.Census.F4005f0.step400908⟩,
  ⟨(0x40090a, (.ord .keep (.fall 0x40090e))), ProvableZdr.Gate.Proof.Census.F4005f0.step40090a⟩,
  ⟨(0x40090e, (.ord .keep (.branch 0x400925 (some 0x400910)))), ProvableZdr.Gate.Proof.Census.F4005f0.step40090e⟩,
  ⟨(0x400910, (.ord .keep (.branch 0x4008db none))), ProvableZdr.Gate.Proof.Census.F4005f0.step400910⟩,
  ⟨(0x400920, (.ord .keep (.fall 0x400923))), ProvableZdr.Gate.Proof.Census.F4005f0.step400920⟩,
  ⟨(0x400923, (.ord .keep (.branch 0x400900 (some 0x400925)))), ProvableZdr.Gate.Proof.Census.F4005f0.step400923⟩,
  ⟨(0x400925, (.ord .keep (.fall 0x40092e))), ProvableZdr.Gate.Proof.Census.F4005f0.step400925⟩,
  ⟨(0x40092e, (.ord .keep (.fall 0x400937))), ProvableZdr.Gate.Proof.Census.F4005f0.step40092e⟩,
  ⟨(0x400937, (.ord .keep (.fall 0x400940))), ProvableZdr.Gate.Proof.Census.F4005f0.step400937⟩,
  ⟨(0x400940, (.ord .keep (.fall 0x400949))), ProvableZdr.Gate.Proof.Census.F4005f0.step400940⟩,
  ⟨(0x400949, (.ord .keep (.fall 0x40094b))), ProvableZdr.Gate.Proof.Census.F4005f0.step400949⟩,
  ⟨(0x40094b, (.ord .keep (.fall 0x40094e))), ProvableZdr.Gate.Proof.Census.F4005f0.step40094b⟩,
  ⟨(0x40094e, (.ord .keep (.fall 0x400951))), ProvableZdr.Gate.Proof.Census.F4005f0.step40094e⟩,
  ⟨(0x400951, (.ord (.callPush 5) (.callDirect 0x400330))), ProvableZdr.Gate.Proof.Census.F4005f0.step400951⟩,
  ⟨(0x400956, (.ord .keep (.fall 0x40095a))), ProvableZdr.Gate.Proof.Census.F4005f0.step400956⟩,
  ⟨(0x40095a, (.ord .keep (.branch 0x400920 (some 0x40095c)))), ProvableZdr.Gate.Proof.Census.F4005f0.step40095a⟩,
  ⟨(0x40095c, (.ord .keep (.fall 0x400961))), ProvableZdr.Gate.Proof.Census.F4005f0.step40095c⟩,
  ⟨(0x400961, (.ord .keep (.fall 0x400966))), ProvableZdr.Gate.Proof.Census.F4005f0.step400961⟩,
  ⟨(0x400966, (.ord .keep (.fall 0x40096b))), ProvableZdr.Gate.Proof.Census.F4005f0.step400966⟩,
  ⟨(0x40096b, (.ord .keep (.fall 0x400970))), ProvableZdr.Gate.Proof.Census.F4005f0.step40096b⟩,
  ⟨(0x400970, (.ord .keep (.branch 0x400937 none))), ProvableZdr.Gate.Proof.Census.F4005f0.step400970⟩,
  ⟨(0x4009a6, (.ord (.add 0x28) (.fall 0x4009aa))), ProvableZdr.Gate.Proof.Census.F400980P0.step4009a6⟩,
  ⟨(0x4009aa, (.ord (.add 0x8) (.fall 0x4009ab))), ProvableZdr.Gate.Proof.Census.F400980P0.step4009aa⟩,
  ⟨(0x4009ab, (.ord (.add 0x8) (.fall 0x4009ad))), ProvableZdr.Gate.Proof.Census.F400980P0.step4009ab⟩,
  ⟨(0x4009ad, (.ord (.add 0x8) (.fall 0x4009af))), ProvableZdr.Gate.Proof.Census.F400980P0.step4009ad⟩,
  ⟨(0x4009af, (.ord (.add 0x8) (.fall 0x4009b1))), ProvableZdr.Gate.Proof.Census.F400980P0.step4009af⟩,
  ⟨(0x4009b1, (.ord (.add 0x8) (.fall 0x4009b3))), ProvableZdr.Gate.Proof.Census.F400980P0.step4009b1⟩,
  ⟨(0x4009b3, (.ord (.add 0x8) (.fall 0x4009b4))), ProvableZdr.Gate.Proof.Census.F400980P0.step4009b3⟩,
  ⟨(0x4009b4, (.ord .retPop .ret)), ProvableZdr.Gate.Proof.Census.F400980P0.step4009b4⟩,
  ⟨(0x400ecf, (.ord .keep (.fall 0x400ed2))), ProvableZdr.Gate.Proof.Census.F400980P1.step400ecf⟩,
  ⟨(0x400ed2, (.ord .keep (.branch 0x4009a6 (some 0x400ed8)))), ProvableZdr.Gate.Proof.Census.F400980P1.step400ed2⟩,
  ⟨(0x40398d, (.ord .keep (.fall 0x403994))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step40398d⟩,
  ⟨(0x403994, (.ord .keep (.fall 0x403997))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403994⟩,
  ⟨(0x403997, (.ord .keep (.branch 0x4039c7 (some 0x403999)))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403997⟩,
  ⟨(0x403999, (.ord .keep (.fall 0x40399c))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403999⟩,
  ⟨(0x40399c, (.ord (.callPush 5) (.callDirect 0x400280))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step40399c⟩,
  ⟨(0x4039a1, (.ord .keep (.fall 0x4039ac))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step4039a1⟩,
  ⟨(0x4039ac, (.ord .keep (.fall 0x4039b7))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step4039ac⟩,
  ⟨(0x4039b7, (.ord .keep (.fall 0x4039bf))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step4039b7⟩,
  ⟨(0x4039bf, (.ord .keep (.fall 0x4039c2))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step4039bf⟩,
  ⟨(0x4039c2, (.ord (.callPush 5) (.callDirect 0x400260))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step4039c2⟩,
  ⟨(0x4039c7, (.ord .keep (.fall 0x4039ce))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step4039c7⟩,
  ⟨(0x4039ce, (.ord .keep (.fall 0x4039d4))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step4039ce⟩,
  ⟨(0x4039d4, (.ord .keep (.fall 0x4039da))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step4039d4⟩,
  ⟨(0x4039da, (.ord .keep (.fall 0x4039dd))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step4039da⟩,
  ⟨(0x4039dd, (.ord .keep (.fall 0x4039e0))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step4039dd⟩,
  ⟨(0x4039e0, (.ord .keep (.fall 0x4039e4))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step4039e0⟩,
  ⟨(0x4039e4, (.ord .keep (.branch 0x403a00 (some 0x4039e6)))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step4039e4⟩,
  ⟨(0x4039e6, (.ord .keep (.fall 0x4039e9))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step4039e6⟩,
  ⟨(0x4039e9, (.ord .keep (.fall 0x4039ec))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step4039e9⟩,
  ⟨(0x4039ec, (.ord .keep (.branch 0x403a40 (some 0x4039ee)))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step4039ec⟩,
  ⟨(0x4039ee, (.ord .keep (.fall 0x4039f1))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step4039ee⟩,
  ⟨(0x4039f1, (.ord .keep (.branch 0x403a40 (some 0x4039f3)))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step4039f1⟩,
  ⟨(0x4039f3, (.ord .keep (.fall 0x4039f7))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step4039f3⟩,
  ⟨(0x4039f7, (.ord .keep (.branch 0x403a17 none))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step4039f7⟩,
  ⟨(0x403a00, (.ord .keep (.fall 0x403a03))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a00⟩,
  ⟨(0x403a03, (.ord .keep (.fall 0x403a07))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a03⟩,
  ⟨(0x403a07, (.ord .keep (.branch 0x4057dd (some 0x403a0d)))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a07⟩,
  ⟨(0x403a0d, (.ord .keep (.fall 0x403a11))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a0d⟩,
  ⟨(0x403a11, (.ord .keep (.fall 0x403a15))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a11⟩,
  ⟨(0x403a15, (.ord .keep (.fall 0x403a17))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a15⟩,
  ⟨(0x403a17, (.ord .keep (.fall 0x403a1a))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a17⟩,
  ⟨(0x403a1a, (.ord .keep (.fall 0x403a20))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a1a⟩,
  ⟨(0x403a20, (.ord .keep (.fall 0x403a23))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a20⟩,
  ⟨(0x403a23, (.ord .keep (.fall 0x403a26))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a23⟩,
  ⟨(0x403a26, (.ord .keep (.branch 0x4039e0 (some 0x403a28)))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a26⟩,
  ⟨(0x403a28, (.ord (.callPush 5) (.callDirect 0x400220))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a28⟩,
  ⟨(0x403a2d, (.ord .keep (.fall 0x403a30))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a2d⟩,
  ⟨(0x403a30, (.ord .keep (.branch 0x4039e0 none))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a30⟩,
  ⟨(0x403a40, (.ord .keep (.fall 0x403a44))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a40⟩,
  ⟨(0x403a44, (.ord .keep (.branch 0x403a54 (some 0x403a46)))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a44⟩,
  ⟨(0x403a46, (.ord .keep (.fall 0x403a49))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a46⟩,
  ⟨(0x403a49, (.ord .keep (.fall 0x403a4d))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a49⟩,
  ⟨(0x403a4d, (.ord .keep (.branch 0x403a0d (some 0x403a4f)))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a4d⟩,
  ⟨(0x403a4f, (.ord .keep (.branch 0x4057dd none))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a4f⟩,
  ⟨(0x403a54, (.ord .keep (.fall 0x403a58))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a54⟩,
  ⟨(0x403a58, (.ord .keep (.fall 0x403a5c))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a58⟩,
  ⟨(0x403a5c, (.ord .keep (.fall 0x403a5f))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a5c⟩,
  ⟨(0x403a5f, (.ord .keep (.branch 0x403a17 none))), ProvableZdr.Gate.Proof.Census.F4011a0P10.step403a5f⟩,
  ⟨(0x4057dd, (.ord .keep (.fall 0x4057e4))), ProvableZdr.Gate.Proof.Census.F4011a0P18.step4057dd⟩,
  ⟨(0x4057e4, (.ord (.add 0x5f8) (.fall 0x4057eb))), ProvableZdr.Gate.Proof.Census.F4011a0P18.step4057e4⟩,
  ⟨(0x4057eb, (.ord (.add 0x8) (.fall 0x4057ec))), ProvableZdr.Gate.Proof.Census.F4011a0P18.step4057eb⟩,
  ⟨(0x4057ec, (.ord (.add 0x8) (.fall 0x4057ee))), ProvableZdr.Gate.Proof.Census.F4011a0P18.step4057ec⟩,
  ⟨(0x4057ee, (.ord (.add 0x8) (.fall 0x4057f0))), ProvableZdr.Gate.Proof.Census.F4011a0P18.step4057ee⟩,
  ⟨(0x4057f0, (.ord (.add 0x8) (.fall 0x4057f2))), ProvableZdr.Gate.Proof.Census.F4011a0P18.step4057f0⟩,
  ⟨(0x4057f2, (.ord (.add 0x8) (.fall 0x4057f4))), ProvableZdr.Gate.Proof.Census.F4011a0P18.step4057f2⟩,
  ⟨(0x4057f4, (.ord (.add 0x8) (.fall 0x4057f5))), ProvableZdr.Gate.Proof.Census.F4011a0P18.step4057f4⟩,
  ⟨(0x4057f5, (.ord .retPop .ret)), ProvableZdr.Gate.Proof.Census.F4011a0P18.step4057f5⟩]

/-- The census kind of a listed PC. -/
def cleanupKinds : List (Nat × StepKind) := [
  (0x40000f, (.ord .keep (.branch 0x400083 none))),
  (0x400025, (.ord .fromR12 (.fall 0x400028))),
  (0x400028, (.ord (.add 0x8) (.fall 0x40002a))),
  (0x40002a, (.ord .keep (.fall 0x40002d))),
  (0x40002d, (.ord .keep (.fall 0x400034))),
  (0x400034, (.ord .keep (.fall 0x400039))),
  (0x400039, (.ord .keep (.fall 0x40003b))),
  (0x40003b, (.ord .keep (.rep 0x40003e))),
  (0x40003e, (.ord (.callPush 5) (.callDirect 0x400047))),
  (0x400043, (.ord .keep (.fall 0x400046))),
  (0x400046, (.ord .retPop .ret)),
  (0x400047, (.ord .keep (.fall 0x400049))),
  (0x400049, (.ord .keep (.fall 0x400050))),
  (0x400050, (.ord .keep (.fall 0x400057))),
  (0x400057, (.ord .keep (.fall 0x40005a))),
  (0x40005a, (.ord .keep (.rep 0x40005c))),
  (0x40005c, (.ord .keep (.fall 0x400063))),
  (0x400063, (.ord .keep (.fall 0x40006a))),
  (0x40006a, (.ord .keep (.fall 0x40006d))),
  (0x40006d, (.ord .keep (.rep 0x40006f))),
  (0x40006f, (.ord .keep (.fall 0x400076))),
  (0x400076, (.ord .keep (.fall 0x40007d))),
  (0x40007d, (.ord .keep (.fall 0x400080))),
  (0x400080, (.ord .keep (.rep 0x400082))),
  (0x400082, (.ord .retPop .ret)),
  (0x40008a, (.ord (.callPush 5) (.callDirect 0x4005f0))),
  (0x40008f, (.ord (.callPush 5) (.callDirect 0x400047))),
  (0x400094, (.ord .keep (.fall 0x400096))),
  (0x400096, (.ord .keep (.fall 0x40009d))),
  (0x40009d, (.ord .keep (.fall 0x4000a4))),
  (0x4000a4, (.ord .keep (.fall 0x4000a7))),
  (0x4000a7, (.ord .keep (.rep 0x4000a9))),
  (0x4000a9, (.ord .keep (.fall 0x4000ae))),
  (0x4000ae, .sys),
  (0x4000b0, (.ord .keep (.branch 0x4000a9 none))),
  (0x400220, (.ord .keep (.fall 0x400222))),
  (0x400222, (.ord .keep (.fall 0x400224))),
  (0x400224, (.ord .keep (.fall 0x400227))),
  (0x400227, (.ord .keep (.fall 0x40022a))),
  (0x40022a, (.ord .keep (.fall 0x40022d))),
  (0x40022d, (.ord .keep (.fall 0x400232))),
  (0x400232, .sys),
  (0x400234, (.ord .retPop .ret)),
  (0x400260, (.ord .keep (.fall 0x400262))),
  (0x400262, (.ord .keep (.fall 0x400265))),
  (0x400265, (.ord .keep (.fall 0x400268))),
  (0x400268, (.ord .keep (.fall 0x40026b))),
  (0x40026b, (.ord .keep (.fall 0x400270))),
  (0x400270, .sys),
  (0x400272, (.ord .retPop .ret)),
  (0x400280, (.ord .keep (.fall 0x400285))),
  (0x400285, (.ord .keep (.fall 0x400287))),
  (0x400287, (.ord .keep (.fall 0x40028a))),
  (0x40028a, (.ord .keep (.fall 0x40028d))),
  (0x40028d, (.ord .keep (.fall 0x400290))),
  (0x400290, (.ord .keep (.fall 0x400295))),
  (0x400295, .sys),
  (0x400297, (.ord .retPop .ret)),
  (0x400330, (.ord .keep (.fall 0x400333))),
  (0x400333, (.ord .keep (.fall 0x400336))),
  (0x400336, (.ord .keep (.fall 0x400339))),
  (0x400339, (.ord .keep (.fall 0x40033e))),
  (0x40033e, (.ord .keep (.fall 0x400341))),
  (0x400341, (.ord .keep (.fall 0x400344))),
  (0x400344, (.ord .keep (.fall 0x400349))),
  (0x400349, .sys),
  (0x40034b, (.ord .retPop .ret)),
  (0x4003d0, (.ord .keep (.fall 0x4003d7))),
  (0x4003d7, (.ord .keep (.fall 0x4003dc))),
  (0x4003dc, (.ord .keep (.fall 0x4003e1))),
  (0x4003e1, (.ord .keep (.fall 0x4003e6))),
  (0x4003e6, .sys),
  (0x4003e8, (.ord .retPop .ret)),
  (0x4005f0, (.ord .keep (.fall 0x4005f7))),
  (0x4005f7, (.ord .keep (.branch 0x4008e5 (some 0x4005fd)))),
  (0x4005fd, (.ord (.add 0xfffffffffffffff8) (.fall 0x4005fe))),
  (0x4005fe, (.ord (.add 0xfffffffffffffff8) (.fall 0x400600))),
  (0x400600, (.ord (.add 0xfffffffffffffff8) (.fall 0x400602))),
  (0x400602, (.ord (.add 0xfffffffffffffff8) (.fall 0x400603))),
  (0x400603, (.ord (.add 0xffffffffffffffd8) (.fall 0x400607))),
  (0x400607, (.ord .keep (.fall 0x40060e))),
  (0x40060e, (.ord .keep (.branch 0x4008c9 (some 0x400614)))),
  (0x400614, (.ord .keep (.fall 0x40061b))),
  (0x40061b, (.ord .keep (.fall 0x40061e))),
  (0x40061e, (.ord .keep (.branch 0x400648 (some 0x400620)))),
  (0x400620, (.ord .keep (.fall 0x400623))),
  (0x400623, (.ord (.callPush 5) (.callDirect 0x400280))),
  (0x400628, (.ord .keep (.fall 0x400633))),
  (0x400633, (.ord .keep (.fall 0x40063b))),
  (0x40063b, (.ord .keep (.fall 0x400640))),
  (0x400640, (.ord .keep (.fall 0x400643))),
  (0x400643, (.ord (.callPush 5) (.callDirect 0x400260))),
  (0x400648, (.ord .keep (.fall 0x40064d))),
  (0x40064d, (.ord .keep (.fall 0x400653))),
  (0x400653, (.ord .keep (.fall 0x400656))),
  (0x400656, (.ord .keep (.fall 0x40065d))),
  (0x40065d, (.ord .keep (.fall 0x400660))),
  (0x400660, (.ord .keep (.fall 0x400664))),
  (0x400664, (.ord .keep (.branch 0x400680 (some 0x400666)))),
  (0x400666, (.ord .keep (.fall 0x400669))),
  (0x400669, (.ord .keep (.fall 0x40066c))),
  (0x40066c, (.ord .keep (.branch 0x4006c0 (some 0x40066e)))),
  (0x40066e, (.ord .keep (.fall 0x400674))),
  (0x400674, (.ord .keep (.branch 0x4006c0 (some 0x400676)))),
  (0x400676, (.ord .keep (.fall 0x40067a))),
  (0x40067a, (.ord .keep (.branch 0x400696 none))),
  (0x400680, (.ord .keep (.fall 0x400683))),
  (0x400683, (.ord .keep (.fall 0x400687))),
  (0x400687, (.ord .keep (.branch 0x4006e1 (some 0x400689)))),
  (0x400689, (.ord .keep (.fall 0x400690))),
  (0x400690, (.ord .keep (.fall 0x400694))),
  (0x400694, (.ord .keep (.fall 0x400696))),
  (0x400696, (.ord .keep (.fall 0x400699))),
  (0x400699, (.ord .keep (.fall 0x40069f))),
  (0x40069f, (.ord .keep (.fall 0x4006a2))),
  (0x4006a2, (.ord .keep (.fall 0x4006a5))),
  (0x4006a5, (.ord .keep (.branch 0x400660 (some 0x4006a7)))),
  (0x4006a7, (.ord (.callPush 5) (.callDirect 0x400220))),
  (0x4006ac, (.ord .keep (.fall 0x4006af))),
  (0x4006af, (.ord .keep (.branch 0x400660 none))),
  (0x4006c0, (.ord .keep (.fall 0x4006c4))),
  (0x4006c4, (.ord .keep (.branch 0x4006d1 (some 0x4006c6)))),
  (0x4006c6, (.ord .keep (.fall 0x4006c9))),
  (0x4006c9, (.ord .keep (.fall 0x4006cd))),
  (0x4006cd, (.ord .keep (.branch 0x400689 (some 0x4006cf)))),
  (0x4006cf, (.ord .keep (.branch 0x4006e1 none))),
  (0x4006d1, (.ord .keep (.fall 0x4006d8))),
  (0x4006d8, (.ord .keep (.fall 0x4006dc))),
  (0x4006dc, (.ord .keep (.fall 0x4006df))),
  (0x4006df, (.ord .keep (.branch 0x400696 none))),
  (0x4006e1, (.ord .keep (.fall 0x4006e8))),
  (0x4006e8, (.ord .keep (.fall 0x4006f2))),
  (0x4006f2, (.ord .keep (.fall 0x4006f5))),
  (0x4006f5, (.ord .keep (.branch 0x4006fc (some 0x4006f7)))),
  (0x4006f7, (.ord (.callPush 5) (.callDirect 0x400220))),
  (0x4006fc, (.ord .keep (.fall 0x400703))),
  (0x400703, (.ord .keep (.branch 0x4007e9 (some 0x400709)))),
  (0x400709, (.ord .keep (.fall 0x400710))),
  (0x400710, (.ord .keep (.fall 0x400717))),
  (0x400717, (.ord .keep (.fall 0x40071e))),
  (0x40071e, (.ord .keep (.fall 0x400725))),
  (0x400725, (.ord .keep (.fall 0x40072c))),
  (0x40072c, (.ord .keep (.fall 0x400733))),
  (0x400733, (.ord .keep (.fall 0x40073a))),
  (0x40073a, (.ord .keep (.fall 0x400741))),
  (0x400741, (.ord .keep (.fall 0x400748))),
  (0x400748, (.ord .keep (.fall 0x40074f))),
  (0x40074f, (.ord .keep (.fall 0x400756))),
  (0x400756, (.ord .keep (.fall 0x40075d))),
  (0x40075d, (.ord .keep (.fall 0x400764))),
  (0x400764, (.ord .keep (.fall 0x40076b))),
  (0x40076b, (.ord .keep (.fall 0x400772))),
  (0x400772, (.ord .keep (.fall 0x400779))),
  (0x400779, (.ord .keep (.fall 0x400780))),
  (0x400780, (.ord .keep (.fall 0x400787))),
  (0x400787, (.ord .keep (.fall 0x40078e))),
  (0x40078e, (.ord .keep (.fall 0x400795))),
  (0x400795, (.ord .keep (.fall 0x40079c))),
  (0x40079c, (.ord .keep (.fall 0x4007a3))),
  (0x4007a3, (.ord .keep (.fall 0x4007aa))),
  (0x4007aa, (.ord .keep (.fall 0x4007b1))),
  (0x4007b1, (.ord .keep (.fall 0x4007b8))),
  (0x4007b8, (.ord .keep (.fall 0x4007bf))),
  (0x4007bf, (.ord .keep (.fall 0x4007c6))),
  (0x4007c6, (.ord .keep (.fall 0x4007cd))),
  (0x4007cd, (.ord .keep (.fall 0x4007d4))),
  (0x4007d4, (.ord .keep (.fall 0x4007db))),
  (0x4007db, (.ord .keep (.fall 0x4007e2))),
  (0x4007e2, (.ord .keep (.fall 0x4007e9))),
  (0x4007e9, (.ord .keep (.fall 0x4007f0))),
  (0x4007f0, (.ord .keep (.fall 0x4007f7))),
  (0x4007f7, (.ord .keep (.fall 0x4007fe))),
  (0x4007fe, (.ord .keep (.fall 0x400805))),
  (0x400805, (.ord .keep (.fall 0x40080c))),
  (0x40080c, (.ord .keep (.fall 0x400813))),
  (0x400813, (.ord .keep (.fall 0x40081a))),
  (0x40081a, (.ord .keep (.fall 0x400821))),
  (0x400821, (.ord .keep (.fall 0x400828))),
  (0x400828, (.ord .keep (.fall 0x40082f))),
  (0x40082f, (.ord .keep (.fall 0x400836))),
  (0x400836, (.ord .keep (.fall 0x40083d))),
  (0x40083d, (.ord .keep (.fall 0x400844))),
  (0x400844, (.ord .keep (.fall 0x40084b))),
  (0x40084b, (.ord .keep (.fall 0x400852))),
  (0x400852, (.ord .keep (.fall 0x400859))),
  (0x400859, (.ord .keep (.fall 0x400860))),
  (0x400860, (.ord .keep (.fall 0x400867))),
  (0x400867, (.ord .keep (.fall 0x40086e))),
  (0x40086e, (.ord .keep (.fall 0x400875))),
  (0x400875, (.ord .keep (.fall 0x40087c))),
  (0x40087c, (.ord .keep (.fall 0x400883))),
  (0x400883, (.ord .keep (.fall 0x40088a))),
  (0x40088a, (.ord .keep (.fall 0x400891))),
  (0x400891, (.ord .keep (.fall 0x400898))),
  (0x400898, (.ord .keep (.fall 0x40089f))),
  (0x40089f, (.ord .keep (.fall 0x4008a6))),
  (0x4008a6, (.ord .keep (.fall 0x4008ad))),
  (0x4008ad, (.ord .keep (.fall 0x4008b4))),
  (0x4008b4, (.ord .keep (.fall 0x4008bb))),
  (0x4008bb, (.ord .keep (.fall 0x4008c2))),
  (0x4008c2, (.ord .keep (.fall 0x4008c9))),
  (0x4008c9, (.ord (.callPush 5) (.callDirect 0x4003d0))),
  (0x4008ce, (.ord .keep (.fall 0x4008d1))),
  (0x4008d1, (.ord .keep (.branch 0x4008e6 (some 0x4008d3)))),
  (0x4008d3, (.ord .keep (.fall 0x4008d6))),
  (0x4008d6, (.ord (.callPush 5) (.callDirect 0x400220))),
  (0x4008db, (.ord (.add 0x28) (.fall 0x4008df))),
  (0x4008df, (.ord (.add 0x8) (.fall 0x4008e0))),
  (0x4008e0, (.ord (.add 0x8) (.fall 0x4008e2))),
  (0x4008e2, (.ord (.add 0x8) (.fall 0x4008e4))),
  (0x4008e4, (.ord (.add 0x8) (.fall 0x4008e5))),
  (0x4008e5, (.ord .retPop .ret)),
  (0x4008e6, (.ord .keep (.fall 0x4008eb))),
  (0x4008eb, (.ord .keep (.fall 0x4008f0))),
  (0x4008f0, (.ord .keep (.branch 0x40090a none))),
  (0x400900, (.ord (.callPush 5) (.callDirect 0x4003d0))),
  (0x400905, (.ord .keep (.fall 0x400908))),
  (0x400908, (.ord .keep (.branch 0x4008d3 (some 0x40090a)))),
  (0x40090a, (.ord .keep (.fall 0x40090e))),
  (0x40090e, (.ord .keep (.branch 0x400925 (some 0x400910)))),
  (0x400910, (.ord .keep (.branch 0x4008db none))),
  (0x400920, (.ord .keep (.fall 0x400923))),
  (0x400923, (.ord .keep (.branch 0x400900 (some 0x400925)))),
  (0x400925, (.ord .keep (.fall 0x40092e))),
  (0x40092e, (.ord .keep (.fall 0x400937))),
  (0x400937, (.ord .keep (.fall 0x400940))),
  (0x400940, (.ord .keep (.fall 0x400949))),
  (0x400949, (.ord .keep (.fall 0x40094b))),
  (0x40094b, (.ord .keep (.fall 0x40094e))),
  (0x40094e, (.ord .keep (.fall 0x400951))),
  (0x400951, (.ord (.callPush 5) (.callDirect 0x400330))),
  (0x400956, (.ord .keep (.fall 0x40095a))),
  (0x40095a, (.ord .keep (.branch 0x400920 (some 0x40095c)))),
  (0x40095c, (.ord .keep (.fall 0x400961))),
  (0x400961, (.ord .keep (.fall 0x400966))),
  (0x400966, (.ord .keep (.fall 0x40096b))),
  (0x40096b, (.ord .keep (.fall 0x400970))),
  (0x400970, (.ord .keep (.branch 0x400937 none))),
  (0x4009a6, (.ord (.add 0x28) (.fall 0x4009aa))),
  (0x4009aa, (.ord (.add 0x8) (.fall 0x4009ab))),
  (0x4009ab, (.ord (.add 0x8) (.fall 0x4009ad))),
  (0x4009ad, (.ord (.add 0x8) (.fall 0x4009af))),
  (0x4009af, (.ord (.add 0x8) (.fall 0x4009b1))),
  (0x4009b1, (.ord (.add 0x8) (.fall 0x4009b3))),
  (0x4009b3, (.ord (.add 0x8) (.fall 0x4009b4))),
  (0x4009b4, (.ord .retPop .ret)),
  (0x400ecf, (.ord .keep (.fall 0x400ed2))),
  (0x400ed2, (.ord .keep (.branch 0x4009a6 (some 0x400ed8)))),
  (0x40398d, (.ord .keep (.fall 0x403994))),
  (0x403994, (.ord .keep (.fall 0x403997))),
  (0x403997, (.ord .keep (.branch 0x4039c7 (some 0x403999)))),
  (0x403999, (.ord .keep (.fall 0x40399c))),
  (0x40399c, (.ord (.callPush 5) (.callDirect 0x400280))),
  (0x4039a1, (.ord .keep (.fall 0x4039ac))),
  (0x4039ac, (.ord .keep (.fall 0x4039b7))),
  (0x4039b7, (.ord .keep (.fall 0x4039bf))),
  (0x4039bf, (.ord .keep (.fall 0x4039c2))),
  (0x4039c2, (.ord (.callPush 5) (.callDirect 0x400260))),
  (0x4039c7, (.ord .keep (.fall 0x4039ce))),
  (0x4039ce, (.ord .keep (.fall 0x4039d4))),
  (0x4039d4, (.ord .keep (.fall 0x4039da))),
  (0x4039da, (.ord .keep (.fall 0x4039dd))),
  (0x4039dd, (.ord .keep (.fall 0x4039e0))),
  (0x4039e0, (.ord .keep (.fall 0x4039e4))),
  (0x4039e4, (.ord .keep (.branch 0x403a00 (some 0x4039e6)))),
  (0x4039e6, (.ord .keep (.fall 0x4039e9))),
  (0x4039e9, (.ord .keep (.fall 0x4039ec))),
  (0x4039ec, (.ord .keep (.branch 0x403a40 (some 0x4039ee)))),
  (0x4039ee, (.ord .keep (.fall 0x4039f1))),
  (0x4039f1, (.ord .keep (.branch 0x403a40 (some 0x4039f3)))),
  (0x4039f3, (.ord .keep (.fall 0x4039f7))),
  (0x4039f7, (.ord .keep (.branch 0x403a17 none))),
  (0x403a00, (.ord .keep (.fall 0x403a03))),
  (0x403a03, (.ord .keep (.fall 0x403a07))),
  (0x403a07, (.ord .keep (.branch 0x4057dd (some 0x403a0d)))),
  (0x403a0d, (.ord .keep (.fall 0x403a11))),
  (0x403a11, (.ord .keep (.fall 0x403a15))),
  (0x403a15, (.ord .keep (.fall 0x403a17))),
  (0x403a17, (.ord .keep (.fall 0x403a1a))),
  (0x403a1a, (.ord .keep (.fall 0x403a20))),
  (0x403a20, (.ord .keep (.fall 0x403a23))),
  (0x403a23, (.ord .keep (.fall 0x403a26))),
  (0x403a26, (.ord .keep (.branch 0x4039e0 (some 0x403a28)))),
  (0x403a28, (.ord (.callPush 5) (.callDirect 0x400220))),
  (0x403a2d, (.ord .keep (.fall 0x403a30))),
  (0x403a30, (.ord .keep (.branch 0x4039e0 none))),
  (0x403a40, (.ord .keep (.fall 0x403a44))),
  (0x403a44, (.ord .keep (.branch 0x403a54 (some 0x403a46)))),
  (0x403a46, (.ord .keep (.fall 0x403a49))),
  (0x403a49, (.ord .keep (.fall 0x403a4d))),
  (0x403a4d, (.ord .keep (.branch 0x403a0d (some 0x403a4f)))),
  (0x403a4f, (.ord .keep (.branch 0x4057dd none))),
  (0x403a54, (.ord .keep (.fall 0x403a58))),
  (0x403a58, (.ord .keep (.fall 0x403a5c))),
  (0x403a5c, (.ord .keep (.fall 0x403a5f))),
  (0x403a5f, (.ord .keep (.branch 0x403a17 none))),
  (0x4057dd, (.ord .keep (.fall 0x4057e4))),
  (0x4057e4, (.ord (.add 0x5f8) (.fall 0x4057eb))),
  (0x4057eb, (.ord (.add 0x8) (.fall 0x4057ec))),
  (0x4057ec, (.ord (.add 0x8) (.fall 0x4057ee))),
  (0x4057ee, (.ord (.add 0x8) (.fall 0x4057f0))),
  (0x4057f0, (.ord (.add 0x8) (.fall 0x4057f2))),
  (0x4057f2, (.ord (.add 0x8) (.fall 0x4057f4))),
  (0x4057f4, (.ord (.add 0x8) (.fall 0x4057f5))),
  (0x4057f5, (.ord .retPop .ret))]

set_option maxRecDepth 100000 in
theorem cleanupKinds_eq : cleanupKinds = cleanupSpecs.map (fun q => (q.1.1.toNat, q.1.2)) := by
  decide +kernel

theorem spec_of_kinds {pc : Nat} {k : StepKind} (mem : (pc, k) ∈ cleanupKinds) :
    StepSpec (BitVec.ofNat 64 pc) k := by
  rw [cleanupKinds_eq] at mem
  obtain ⟨⟨⟨p, k'⟩, spec⟩, _, eq⟩ := List.mem_map.mp mem
  cases eq
  have back : BitVec.ofNat 64 p.toNat = p := by simp
  rw [back]
  exact @spec

def kindOf (pc : Nat) : Option StepKind := (cleanupKinds.find? (·.1 == pc)).map (·.2)

theorem kindOf_mem {pc : Nat} {k : StepKind} (found : kindOf pc = some k) : (pc, k) ∈ cleanupKinds := by
  unfold kindOf at found
  obtain ⟨q, hit, rfl⟩ := Option.map_eq_some_iff.mp found
  have same := List.find?_some hit
  have mem := List.mem_of_find?_eq_some hit
  rw [show q = (pc, q.2) from Prod.ext (beq_iff_eq.mp same) rfl] at mem
  exact mem

set_option maxRecDepth 100000 in
theorem cleanupChecked : cleanupTable.all (fun q => (kindOf q.1).any (stepOk q.1 q.2)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cleanupBound : cleanupTable.all (fun q => q.1 < 0x407000) = true := by decide +kernel

theorem bound_of_listed {pc : Nat} {ch : List Nat} (mem : (pc, ch) ∈ cleanupTable) : pc < 0x407000 := by
  simpa using List.all_eq_true.mp cleanupBound _ mem

set_option maxRecDepth 100000 in
/-- The SYSCALL instructions of the table are the six cleanup wrappers. -/
theorem cleanupSyscalls : cleanupTable.all (fun q => !(syscallPCs.map BitVec.toNat).contains q.1 ||
    [0x4000ae, 0x400232, 0x400270, 0x400295, 0x400349, 0x4003e6].contains q.1) = true := by
  decide +kernel


/-- PID 1 selected at a site PC is at a site. -/
theorem enterSite_at_stop {u : KernelState} (sel : Control.selected u) (stop : u.RIP.toNat ∈ siteStops) :
    enterSite u ≠ none := by
  have hcur : (u.external.current != some pid1) = false := by simp [sel.1]
  have husr : (!(u.external.task? pid1).any fun t => t.phase.isUser) = false := by simp [sel.2]
  simp only [siteStops, ReleasePC.failHeaders, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at stop
  rcases stop with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    simp [enterSite, hcur, husr, h, ReleasePC.failHeaders] <;> split <;> simp

theorem okAt_next {dst : Nat} {ch : List Nat} (ok : okAt dst ch = true) {u : KernelState}
    (sel : Control.selected u) (stop : enterSite u = none) (pc : u.RIP.toNat = dst) :
    (u.RIP.toNat, ch) ∈ cleanupTable := by
  rw [pc]
  unfold okAt at ok
  rcases Bool.or_eq_true_iff.mp ok with site | listed
  · exact (enterSite_at_stop sel (pc ▸ List.contains_iff_mem.mp site) stop).elim
  · exact List.contains_iff_mem.mp listed


/-- At `0x400ed2` under the cleanup site, PID 1's `js` is taken: the site was entered at the launch
return `0x400ecf` with `rax < 0`, and `test rax, rax` kept RAX. -/
def LaunchReturnBranch : Prop := ∀ {h s w i u es}, Invariant installed h s w → siteAt h s = .cleanup →
  Control.selected s → s.RIP.toNat = 0x400ed2 → Engine.step P s (.run i) = .next u es →
    u.RIP.toNat = 0x4009a6

private theorem chain_of_kept {h : List Edge} {s u : KernelState} {i es} {se : StackEffect} {ch c : List Nat}
    (sp : se.Holds s u i es) (now : chainOf (callStack h) = ch) (kc : keptChain se ch = some c) :
    chainOf (callStack (h ++ [⟨s,.run i,u,es⟩])) = c := by
  rw [callStack_snoc]
  cases se with
  | keep | add _ | setConst _ | fromR12 =>
    cases kc; rw [sp.2]; exact now
  | retireConst _ => cases kc; rw [sp.2]; rfl
  | callPush _ | retPop => cases kc

private theorem toNat_eq {a : BitVec 64} {n : Nat} (eq : a.toNat = n) : a = BitVec.ofNat 64 n := by
  subst eq; simp

private theorem callLength_bounds {c n : Nat} (len : gateCallLength c = some n) :
    c < 0x407000 ∧ n ≤ 6 := by
  by_cases r : ReleasePC.reached c = true
  · refine ⟨(LiveCryptoDF.reached_bounds r).2, ?_⟩
    simp only [gateCallLength, r, guard, ite_true, pure, Option.pure_def, bind, Option.bind] at len
    split at len
    · cases len; omega
    · split at len
      · cases len; omega
      · split at len
        · cases len; omega
        · cases len
  · simp [gateCallLength, r, guard, failure, Alternative.failure] at len

theorem cleanup_row (branch : LaunchReturnBranch) {h s w i u es} (inv : Invariant installed h s w)
    (site : siteAt h s = .cleanup) (old : SiteControl CleanupAllowed h s) (on : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (stop : enterSite u = none) :
    SiteControl CleanupAllowed (h ++ [⟨s,.run i,u,es⟩]) u := by
  have here : CleanupAllowed (callStack h) s.RIP := old _ (.inl ⟨on,rfl⟩)
  rcases here with stopPC | listed
  · obtain ⟨row, sp, flow⟩ := F400083.step400083 inv on (toNat_eq stopPC) step
    have selected : Control.selected u := ⟨row.current.trans on.1, by rw [row.task]; exact on.2⟩
    refine site_control_selected selected (.inr ?_)
    have dst : u.RIP.toNat = 0x40008a := by rw [flow.1]; rfl
    rw [callStack_snoc, sp.2]
    exact okAt_next (by decide +kernel : okAt 0x40008a [] = true) selected stop dst
  · have checked := List.all_eq_true.mp cleanupChecked _ listed
    dsimp only at checked
    cases hk : kindOf s.RIP.toNat with
    | none => simp [hk] at checked
    | some k =>
    have ok : stepOk s.RIP.toNat (chainOf (callStack h)) k = true := by simpa [hk] using checked
    have actual := spec_of_kinds (kindOf_mem hk) inv on (toNat_eq rfl) step
    cases k with
    | sys =>
      obtain ⟨t, en, found, ph, issue, _, _⟩ := actual
      simp only [stepOk, Bool.and_eq_true] at ok
      have keep : stackChange ⟨s,.run i,u,es⟩ = .keep := stackChange_of_keepPC ok.1
      rintro ctx (⟨sel,rfl⟩ | ⟨t',lookup,parked⟩ | ⟨t',en',v,lookup,carries,rfl⟩)
      · exact (by simp [Control.selected,found,ph,Task.Phase.isUser] at sel : False).elim
      · cases Option.some.inj (found.symm.trans lookup); rw [ph] at parked; cases parked
      · cases Option.some.inj (found.symm.trans lookup)
        rw [ph] at carries
        have same : en' = en := by rcases carries with p | ⟨_,p⟩ | ⟨_,p⟩ <;> cases p; rfl
        subst en'
        refine .inr ?_
        rw [callStack_snoc, keep]
        change (en.returnPoint.rip.toNat, chainOf (callStack h)) ∈ cleanupTable
        rw [issue.ret]
        have small := bound_of_listed listed
        have two : (BitVec.add s.RIP 2).toNat = s.RIP.toNat + 2 := by
          change (s.RIP + 2).toNat = _
          rw [BitVec.toNat_add]; simp; omega
        rw [two]
        exact List.contains_iff_mem.mp ok.2
    | ord se np =>
      obtain ⟨row, sp, flow⟩ := actual
      have selected : Control.selected u := ⟨row.current.trans on.1, by rw [row.task]; exact on.2⟩
      refine site_control_selected selected (.inr ?_)
      cases np with
      | fall d =>
        simp only [stepOk, Option.any_eq_true] at ok
        obtain ⟨c, kc, okd⟩ := ok
        rw [chain_of_kept sp rfl kc]
        exact okAt_next okd selected stop (by rw [flow.1])
      | branch t f =>
        simp only [stepOk, Option.any_eq_true] at ok
        obtain ⟨c, kc, okd⟩ := ok
        rw [chain_of_kept sp rfl kc]
        by_cases ed2 : s.RIP.toNat = 0x400ed2
        · have yes : (s.RIP.toNat == 0x400ed2) = true := beq_iff_eq.mpr ed2
          rw [yes, if_pos rfl] at okd
          exact okAt_next okd selected stop (branch inv site on ed2 step)
        · simp only [show (s.RIP.toNat == 0x400ed2) = false from beq_eq_false_iff_ne.mpr ed2,
            Bool.false_eq_true, ite_false, Bool.and_eq_true] at okd
          rcases flow.2.2.2.2 with dst | ⟨v, choice, dst, _⟩
          · exact okAt_next okd.1 selected stop (by rw [dst])
          · subst choice
            exact okAt_next (by simpa using okd.2) selected stop (by rw [dst])
      | rep f =>
        simp only [stepOk, Option.any_eq_true, Bool.and_eq_true] at ok
        obtain ⟨c, kc, okp, okf⟩ := ok
        rw [chain_of_kept sp rfl kc]
        rcases flow.2.2.2 with same | dst
        · exact okAt_next okp selected stop (by rw [same])
        · exact okAt_next okf selected stop (by rw [dst])
      | callDirect t =>
        simp only [stepOk, Bool.and_eq_true] at ok
        cases se with
        | callPush n =>
          rw [callStack_snoc, sp.2]
          exact okAt_next ok.2 selected stop (by rw [flow.1])
        | _ => simp at ok
      | callIndirect t =>
        simp only [stepOk, Bool.and_eq_true] at ok
        cases se with
        | callPush n =>
          rw [callStack_snoc, sp.2]
          exact okAt_next ok.2 selected stop (by rw [flow.1])
        | _ => simp at ok
      | switch j => simp [stepOk] at ok
      | ret =>
        simp only [stepOk, Bool.and_eq_true, beq_iff_eq] at ok
        obtain ⟨rfl, okr⟩ := ok
        have src := inv.sourceFacts
        obtain ⟨f, tail, head, sp'⟩ := (privconst% ProvableZdr.Gate.Census.StackAligned
          ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) src.extra.stack.toSS inv on
          flow.1.1 flow.1.2.1 flow.1.2.2
        have mem : f ∈ callStack h := head ▸ List.mem_cons_self
        have dest : u.RIP = f.continuation := flow.2.trans ((src.extra.liveFrames f mem).stackTop_eq on sp')
        obtain ⟨_, _, _, _, _, size⟩ := callStack_origin mem
        rw [head] at okr
        simp only [chainOf, List.map_cons, size] at okr
        rw [callStack_snoc, sp.2, head]
        have bounds := callLength_bounds size
        refine okAt_next okr selected stop ?_
        rw [dest]
        have e := BitVec.toNat_add (w := 64) f.edge.before.RIP (BitVec.ofNat 64 f.length)
        change (BitVec.add (n := 64) f.edge.before.RIP (BitVec.ofNat 64 f.length)).toNat = _
        rw [show (BitVec.add (n := 64) f.edge.before.RIP (BitVec.ofNat 64 f.length)).toNat = _ from e,
          BitVec.toNat_ofNat]
        omega


/-- At the overflow cleanup `0x40398d` in `gate_phase`'s clock arm, PID 1's live frames are the
REP caller chain: `gate_phase` called by `record_phase` (`0x400020`), called by `gate_main` at
`0x400eca`, called at boot (`0x40000a`). The clock arm runs only for phase `0x82`, which only the
caller at `0x400eca` passes (`edx`); the other five callers pass 1, 3, 4, 0x85 and `r12d ∈ {2, 6}`. -/
def OverflowChain : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s →
  s.RIP.toNat = 0x40398d → chainOf (callStack h) = [0x400020, 0x400eca, 0x40000a]

/-- At the launch return `0x400ecf` in `gate_main`, the sole live frame is the boot CALL at
`0x40000a` (`gateMainRoot` gives the single frame and its slot `0x44bff8`). -/
def LaunchReturnChain : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s →
  s.RIP.toNat = 0x400ecf → chainOf (callStack h) = [0x40000a]

private theorem cleanup_entry {s : KernelState} (marked : enterSite s = some .cleanup) :
    Control.selected s ∧ (s.RIP.toNat = 0x400083 ∨ s.RIP.toNat = 0x40398d ∨ s.RIP.toNat = 0x400ecf) := by
  unfold enterSite at marked
  split at marked
  · contradiction
  · rename_i visible
    have sel : Control.selected s := by simpa [Control.selected] using visible
    refine ⟨sel, ?_⟩
    split at marked
    · contradiction
    · split at marked <;> (try split at marked) <;> first
        | contradiction
        | (rename_i pc; exact .inl pc)
        | (rename_i pc; exact .inr (.inl pc))
        | (rename_i pc _; exact .inr (.inr pc))
        | (rename_i _ pc; exact .inr (.inr pc))
        | (rename_i pc; exact .inr (.inr pc))
        | skip

theorem cleanup_control (overflow : OverflowChain) (launch : LaunchReturnChain)
    (branch : LaunchReturnBranch) {h s w} (inv : Invariant installed h s w)
    (site : siteAt h s = .cleanup) : SiteControl CleanupAllowed h s := by
  refine site_control_of_rows (site := .cleanup) (by decide) (fun inv => inv.sourceFacts.machine) ?_
    (fun inv site old on step stop => cleanup_row branch inv site old on step stop) inv site
  intro h s w inv marked
  obtain ⟨sel, pc⟩ := cleanup_entry marked
  refine site_control_selected sel ?_
  rcases pc with pc | pc | pc
  · exact .inl pc
  · refine .inr ?_
    rw [pc, overflow inv sel pc]
    decide +kernel
  · refine .inr ?_
    rw [pc, launch inv sel pc]
    decide +kernel

/-- `C1.CleanupIssuedPc` from the cleanup control table. -/
theorem cleanupIssuedPc (overflow : OverflowChain) (launch : LaunchReturnChain)
    (branch : LaunchReturnBranch) : Cleanup.C1.CleanupIssuedPc := by
  intro h s w d u es c _ _ _ _ _ _ _ _ _ issued
  obtain ⟨pre, first, delay, prior, pc, split, src, site, instr, sel, ip, regs⟩ := issued.issue
  refine ⟨pre, first, delay, prior, pc, split, src, site, instr, ip, ?_, regs⟩
  have here := cleanup_control overflow launch branch src site _ (.inl ⟨sel, rfl⟩)
  change CleanupAllowed (callStack pre) first.before.RIP at here
  rw [ip] at here
  have issue : pc.toNat ∈ syscallPCs.map BitVec.toNat := List.mem_map.mpr ⟨pc, regs.site, rfl⟩
  rcases here with stopPC | listed
  · rw [stopPC] at issue
    exact absurd issue (by decide +kernel)
  · have ok := List.all_eq_true.mp cleanupSyscalls _ listed
    have mem : (syscallPCs.map BitVec.toNat).contains pc.toNat = true := List.contains_iff_mem.mpr issue
    dsimp only at ok
    rw [mem, Bool.not_true, Bool.false_or] at ok
    exact List.contains_iff_mem.mp ok

end ProvableZdr.Gate.Proof.Sub.Pid1Sites
