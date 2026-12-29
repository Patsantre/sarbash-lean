import Dogma.ImmediateQuantifiers
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 1500
namespace Dogma.Repeat.Immediate.SeriesLink
open Life Life.Ledger Mixed Revision Integrated Common



def pos (a : Stamp) : Time := ⟨a.time.day,a.time.pos⟩

def completions (t : Moment) (m : Message) :=
  match arrival t m with
  | none => m.sent.prompt.options.map fun a => Pair.Letter.posted (pos m.sent) a
  | some r => m.sent.prompt.options.bind fun a =>
      r.prompt.options.map fun b => Pair.Letter.arrived (pos m.sent) (pos r) a b

def Agrees (t : Moment) (m : Message) (l : Pair.Letter) :=
  (arrival t m=none ∧ ∃ a, m.sent.prompt.allows a=true ∧ l=.posted (pos m.sent) a) ∨
  ∃ r, arrival t m=some r ∧ ∃ a b, m.sent.prompt.allows a=true ∧ r.prompt.allows b=true ∧
    l=.arrived (pos m.sent) (pos r) a b

theorem complete_iff (t m l) : l ∈ completions t m ↔ Agrees t m l := by
  unfold completions Agrees
  cases arrival t m with
  | none =>
    simp [Evidence.option_iff]
    constructor <;> rintro ⟨b,x,rfl⟩ <;> exact ⟨b,x,rfl⟩
  | some r =>
    simp only [Joint.collect,List.mem_map,Evidence.option_iff]
    simp
    constructor <;> rintro ⟨x,y,h,k,rfl⟩ <;> exact ⟨x,y,h,k,rfl⟩

def letters (s : Packet) : Except Fault (List Pair.Letter) :=
  if s.sent.exhaustive≠.yes ∨ s.delivered.exhaustive≠.yes then .error .partialRecord
  else match known s.asOf s.mail with
  | [] => .ok [.absent]
  | [m] => .ok (completions s.asOf m)
  | _ => .error .several

def Possible (s : Packet) (l : Pair.Letter) :=
  s.sent.exhaustive=.yes ∧ s.delivered.exhaustive=.yes ∧
    ((known s.asOf s.mail=[] ∧ l=.absent) ∨
     ∃ m, known s.asOf s.mail=[m] ∧ Agrees s.asOf m l)

theorem letters_iff (s l) : (∃ xs, letters s=.ok xs ∧ l ∈ xs) ↔ Possible s l := by
  unfold letters Possible
  split
  · next h => rcases h with h|h <;> simp [h]
  · next h =>
    simp [not_or] at h
    cases known s.asOf s.mail with
    | nil => simp [h]
    | cons m ms => cases ms <;> simp [h,complete_iff]

def prompt : Pair.Letter → Trigger → Bool
  | .absent, _ => false
  | .posted _ b, .dispatch | .arrived _ _ b _, .dispatch => b
  | .posted _ _, .delivery => false
  | .arrived _ _ _ b, .delivery => b

theorem allowed (s l) (p : Possible s l) (v) :
    ∀ m, known s.asOf s.mail=[m] →
    (timely s.asOf m v).allows (prompt l v)=true := by
  intro m h
  rcases p.2.2 with ⟨q,_⟩|⟨a,k,g⟩
  · rw [q] at h; contradiction
  rw [h] at k
  have ma : m = a := (List.cons.inj k).1
  subst a
  rcases g with ⟨n,b,z,rfl⟩|⟨r,n,a,b,x,y,rfl⟩ <;> cases v <;>
    simp only [timely,act,n,prompt,Option.map,Option.getD] <;> first | assumption | rfl

theorem noPrompt {s l} (p : Possible s l) (v)
    (h : s.outcome v=.missed) : prompt l v=false := by
  rcases p.2.2 with ⟨_,e⟩|⟨m,e,_⟩
  · rw [e];rfl
  have j : m ∈ known s.asOf s.mail := by simp [e]
  obtain ⟨i,k⟩ := List.mem_filter.mp j
  have g := allowed _ _ p v m e
  rw [((failure ..).mp h).2.2 m i k] at g
  simpa [Evidence.allows] using g

theorem positive {s l} (p : Possible s l) (v)
    (h : s.outcome v=.performed) : prompt l v=true := by
  obtain ⟨m,i,k,x,g,e⟩ := (fulfilled ..).mp h
  have j : m ∈ known s.asOf s.mail := List.mem_filter.mpr ⟨i,k⟩
  rcases p.2.2 with ⟨a,_⟩|⟨n,a,_⟩
  · simp [a] at j
  simp [a] at j
  subst n
  simpa [timely,g,e,Evidence.allows] using allowed _ _ p v m a
end Dogma.Repeat.Immediate.SeriesLink
