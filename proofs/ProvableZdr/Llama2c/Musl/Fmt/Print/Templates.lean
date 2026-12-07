import ProvableZdr.Llama2c.Musl.Fmt.Print.Spec

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open Stdio.Formats

/-- A maximal nonempty literal or an ordinary, unmodified conversion. -/
inductive Segment where
  | lit (s : Bytes)
  | arg (k : ArgKind)
  deriving DecidableEq

def segments : PrintTemplate → List Segment
  | .piece => [.arg .pointer]
  | .assistant => [.lit (ascii "Assistant: ")]
  | .checkpoint => [.lit (ascii "Couldn't open file "), .arg .pointer, .lit (ascii "\n")]
  | .tokenizer => [.lit (ascii "couldn't load "), .arg .pointer, .lit (ascii "\n")]
  | .version => [.lit (ascii "Bad version "), .arg .int, .lit (ascii ", need version 2\n")]
  | .string .pair => [.arg .pointer, .arg .pointer]
  | .string .user => [.lit (ascii "[INST] "), .arg .pointer, .lit (ascii " [/INST]")]
  | .string .system => [.lit (ascii "[INST] <<SYS>>\n"), .arg .pointer, .lit (ascii "\n<</SYS>>\n\n"),
      .arg .pointer, .lit (ascii " [/INST]")]

def Segment.bytes : Segment → Bytes
  | .lit s => s
  | .arg k => [37, UInt8.ofNat k.char]

def Segment.kind : Segment → Option ArgKind
  | .lit _ => none
  | .arg k => some k

theorem templateBytes (t : PrintTemplate) : (segments t).flatMap Segment.bytes = t.bytes := by
  cases t with
  | string f => cases f <;> decide +kernel
  | _ => decide +kernel

theorem templateKinds (t : PrintTemplate) : (segments t).filterMap Segment.kind = t.args := by
  cases t with
  | string f => cases f <;> rfl
  | _ => rfl

theorem literalsOrdinary (t : PrintTemplate) :
    ∀ s, Segment.lit s ∈ segments t → s ≠ [] ∧ 37 ∉ s ∧ 0 ∉ s := by
  intro s h
  cases t <;> (try (rename_i f; cases f))
  all_goals simp [segments] at h
  all_goals repeat' apply Or.elim h <;> clear h <;> intro h
  all_goals subst s <;> decide +kernel

/-- Rendering by consuming a segment at a time. A caller supplies the
argument kinds from the template. -/
def renderSegments : List Segment → List ArgVal → Bytes
  | [], _ => []
  | .lit s :: rest, vs => s ++ renderSegments rest vs
  | .arg _ :: rest, v :: vs => v.render ++ renderSegments rest vs
  | .arg _ :: _, [] => []

theorem segmentsRender (t : PrintTemplate) (vs : List ArgVal) (kinds : vs.map ArgVal.kind = t.args) :
    renderSegments (segments t) vs = renderTemplate t vs := by
  cases t <;> (try (rename_i f; cases f))
  all_goals
    rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;>
      simp_all [PrintTemplate.args, segments, renderSegments, renderTemplate, StringFormat.render, List.append_assoc]

end ProvableZdr.Llama2c.Musl.Fmt.Print
