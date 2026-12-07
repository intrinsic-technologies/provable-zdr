namespace ProvableZdr.Gate.Proof.Pid1Prov

namespace Decoder

inductive SavedPointer
  | textResult | textCursor | mapResult | bytesResult | bytesCursor
  deriving DecidableEq

def cursorPairs : List (Nat × Nat) :=
  [(0x405e92, 0x405e96), (0x405f04, 0x405f08), (0x40603c, 0x40603f)]

def SavedPointer.pairs : SavedPointer → List (Nat × Nat)
  | .textResult => [(0x406084, 0x4060ad), (0x40608d, 0x4060ad), (0x4060a5, 0x4060a7),
      (0x4060b0, 0x4060b2), (0x4060ee, 0x40628c), (0x406173, 0x40628c),
      (0x406198, 0x406295), (0x4061ad, 0x406295), (0x4061d0, 0x406295),
      (0x4061dc, 0x406295), (0x4061ff, 0x406295), (0x40620e, 0x406295),
      (0x40621d, 0x406295), (0x406231, 0x406295), (0x406237, 0x406295),
      (0x406240, 0x406295), (0x406249, 0x406295), (0x406253, 0x406295),
      (0x406259, 0x406295), (0x406262, 0x406295), (0x406269, 0x406295),
      (0x406272, 0x406295), (0x406279, 0x406295), (0x406286, 0x40628c),
      (0x406290, 0x4060b2)]
  | .textCursor => [(0x4060d6, 0x4060da)]
  | .mapResult => [(0x4062ce, 0x4062ea), (0x4062d7, 0x4062ea), (0x4062e2, 0x4062f7),
      (0x4062e2, 0x4062e4), (0x4062ed, 0x4062ef), (0x4062fb, 0x4062fd)]
  | .bytesResult => [(0x406330, 0x40634e), (0x406339, 0x40634e), (0x406346, 0x406348),
      (0x40634c, 0x406351), (0x40634e, 0x406351), (0x406371, 0x406373),
      (0x406377, 0x406351), (0x406389, 0x40638d), (0x40638d, 0x406390)]
  | .bytesCursor => [(0x406386, 0x406389)]

private def pointers : List SavedPointer :=
  [.textResult, .textCursor, .mapResult, .bytesResult, .bytesCursor]

/-- The 45 decoder transfers to phase-local pointer stores. -/
def phasePointerEdge (source target : Nat) : Bool :=
  cursorPairs.contains (source,target) ||
    pointers.any (fun p => p.pairs.contains (source,target))

end Decoder

inductive SharedRep where
  | setLead | setWords | setTail | copyLead | copyWords | copyTail

def SharedRep.pc : SharedRep → BitVec 64
  | .setLead => 0x406704 | .setWords => 0x406709 | .setTail => 0x40670f
  | .copyLead => 0x406807 | .copyWords => 0x406813 | .copyTail => 0x40681c

def SharedRep.pred : SharedRep → BitVec 64
  | .setLead => 0x406700 | .setWords => 0x406706 | .setTail => 0x40670c
  | .copyLead => 0x406804 | .copyWords => 0x40680f | .copyTail => 0x406819

def sharedRepEntryPairs : List (Nat × Nat) :=
  [SharedRep.setLead,.setWords,.setTail,.copyLead,.copyWords,.copyTail].map
    (fun p => (p.pred.toNat,p.pc.toNat))

def repSelfPCs : List Nat :=
  [0x40003b, 0x40005a, 0x40006d, 0x400080, 0x4000a7,
   0x406704, 0x406709, 0x40670f, 0x406807, 0x406813, 0x40681c]

/-- Incoming stores in the two preparation-format loops. -/
def formatIndexPairs : List (Nat × Nat) :=
  [(0x402c8d, 0x4032d8), (0x402cd3, 0x402cd7), (0x402cfd, 0x402d01),
   (0x4032d2, 0x4032d8), (0x403331, 0x403334), (0x40334e, 0x403354)]

def encoderHeadLiteralPairs : List (Nat × Nat) :=
  [(0x406456, 0x40649b), (0x40648c, 0x40649b), (0x406498, 0x40649b),
   (0x4064d3, 0x40649b), (0x406516, 0x40649b), (0x4064f0, 0x4064f4)]

def encoderIndexPairs : List (Nat × Nat) :=
  [(0x406491,0x406494), (0x40644a,0x40644d), (0x40647f,0x406482), (0x4064c7,0x4064ca),
   (0x4064ed,0x4064f0), (0x40644d,0x406451), (0x406482,0x406486), (0x4064ca,0x4064ce),
   (0x40650f,0x406512)]

end ProvableZdr.Gate.Proof.Pid1Prov
