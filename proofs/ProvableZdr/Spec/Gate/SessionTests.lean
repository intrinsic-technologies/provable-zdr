import ProvableZdr.Spec.Gate.Session

namespace ProvableZdr.Spec.Gate.Tests
private def attest := (Frame.mk 1 (zeros 32)).encode
private def early := (Frame.mk 0x84 .empty).encode
private def sk := Hpke.be 32 1
private def rawDoc := octets [0xa1,0x6b] ++ "Attestation".toUTF8 ++ octets [0xa1,0x68] ++
  "document".toUTF8 ++ octets [0x42,0xff,0]
private def cleanup : Array Action := #[.closeRequestFds, .truncateModel]
private def conversation := reference [.wire (early ++ attest.extract 0 5),
  .wire (attest.extract 5 attest.size), .sent true, .draw (zeros 32), .draw sk, .nsm rawDoc, .sent true]
#guard conversation.frames == [fail, ⟨0x81, octets [255,0]⟩]
#guard (reference [.wire ("ZGX".toUTF8 ++ zeros 5)]).actions == cleanup
#guard (reference [.wire ("ZG1".toUTF8.push 1 ++ Hpke.be 4 33)]).actions == cleanup
#guard (reference [.wire (attest.extract 0 7)]).actions.isEmpty
#guard (reference [.wire (attest.extract 0 7), .eof, .wire attest]).actions == cleanup
#guard (reference (.wire attest :: List.replicate 8 (.draw (zeros 32)))).actions == cleanup
#guard (document (rawDoc.push 0)).isNone
private def badLoad := step conversation (.wire (Frame.mk 4 (zeros 97)).encode)
#guard (step badLoad (.sent true)).actions == badLoad.actions ++ cleanup
#guard badLoad.frames.getLast? == some fail
#guard (reference [.wire (early ++ attest), .sent false, .draw sk]).actions == #[.send fail] ++ cleanup

private def request := Hpke.be 2 511 ++ octets [0,10,4,21,127] ++ zeros 505 ++
  Hpke.be 2 1 ++ octets [65] ++ zeros 509
#guard (lines request).extract 0 5 == octets [32,32,4,21,127]
#guard (lines request).extract 510 514 == octets [10,65,10]
#guard frameOf .notStarted (octets [255]) == "ZR3N".toUTF8 ++ zeros (5 + 13848)
#guard (frameOf (.exited 127) .empty).extract 0 9 == "ZR3E".toUTF8 ++ zeros 5
#guard (frameOf (.signaled 9) (zeros 13849)).extract 0 9 ==
  "ZR3K".toUTF8 ++ octets [1,0,0,0x36,0x18]
#guard (frameOf (.exited 1) (octets [255])).size == 13857
#guard (Ending.signaled 11).byte == 83

private def keys : Keys := ⟨zeros 16, Hpke.be 16 1⟩
private def badEq := (Frame.mk 2 (Hpke.be 8 1 ++ zeros 1040)).encode
private def endCase : Option Bool := do
  let endCt ← Hpke.gcmSeal keys.req (nonce 1 0) endAAD "END".toUTF8
  let endWire := (Frame.mk 6 (zeros 8 ++ endCt)).encode
  let s := step { phase := .ready keys 0 } (.wire (badEq ++ endWire))
  return (step s (.sent true)).actions == #[.scrubCrypto, .send fail] ++ cleanup
#guard endCase == some true
#guard (step (step { phase := .writing (zeros 16) keys 0 } (.fileResult false)) (.sent false)).actions ==
  #[.send fail] ++ cleanup
#guard (step { phase := .weights (zeros 16) keys 0 }
  (.wire ("ZG1".toUTF8.push 3 ++ Hpke.be 4 672016))).actions == cleanup
#guard observedEnding (127*256) (some 11) == .notStarted
#guard observedEnding (127*256) none == .exited 127
#guard observedEnding 9 none == .signaled 9
-- Keep the fractional millisecond of T through both absolute sleeps.
private def startNs := 1000000001
private def killAt := startNs + 499700000000
private def replyAt := startNs + 500200000000
private def forking := step {phase := .starting keys 0} (.startTime startNs)
private def started := step forking (.forkResult true)
#guard parentFailurePlan replyAt == ⟨replyAt,.notStarted,.empty⟩
#guard started.actions == #[.launch 0, .sleepUntil killAt]
#guard (step started (.wake (killAt - 1))).actions == started.actions
#guard (step started (.wake killAt)).actions.back? == some .killWaitDrain
private def waiting := ({phase := .waitingToReply keys 0 replyAt fail} : Session)
#guard (step waiting (.wake (replyAt - 1))).frames == []
#guard (step waiting (.wake replyAt)).frames == [fail]

private def lastStart := ktimeMax - 500200000000
#guard requestDeadlines lastStart 500000 == some (ktimeMax - 500000000, ktimeMax)
#guard (step {phase := .starting keys 0} (.startTime lastStart)).actions == #[.launch 0]
#guard (step {phase := .starting keys 0} (.startTime (lastStart + 1))).actions == cleanup
#guard (step {phase := .starting keys 0} (.prepareFailed (lastStart + 1))).actions == cleanup

private def validRequest : Option Bool := do
  let ct ← Hpke.gcmSeal keys.req (nonce 0 0) reqAAD request
  let s := step {phase := .ready keys 0} (.wire (Frame.mk 2 (zeros 8 ++ ct)).encode)
  return s.actions == #[.scrubCrypto, .preparePipes (lines request)]
#guard validRequest == some true
private def loadCase : Option Bool := do
  let (enc, sender) ← Hpke.setupBaseS (← Hpke.publicKey sk) (Hpke.be 32 2) info
  let (ct, _) ← sender.seal .empty (Hpke.be 16 17)
  let loading := step conversation (.wire (Frame.mk 4 (enc ++ ct)).encode)
  let writing := step loading (.fileResult true)
  let .weights kw keys 0 := writing.phase | none
  let ready := step {phase := .writing kw keys (chunkCount - 1)} (.fileResult true)
  let [sent] := ready.frames | none
  let key ← sender.exportSecret repAAD 16
  return kw == Hpke.be 16 17 && loading.actions.back? == some .createModel &&
    sent.kind == 0x85 && Hpke.gcmOpen key readyNonce readyAAD sent.body == some "READY".toUTF8
#guard loadCase == some true
private def failedClock := step {phase := .starting keys 0} .clockError
#guard failedClock.frames.isEmpty && failedClock.actions == cleanup
private def retryErase := step failedClock (.truncateResult .retry)
#guard retryErase.actions.back? == some (.sleepFor 1000)
#guard (step retryErase (.wire attest)).actions == retryErase.actions
#guard (step retryErase .retryWake).actions.back? == some .truncateModel
#guard (step (step retryErase .retryWake) (.truncateResult .absent)).actions.toList.reverse.take 2 == [.pause, .wipe]
#guard (step {phase := .collecting keys 0 1000} .waitError).actions == cleanup
end ProvableZdr.Spec.Gate.Tests
