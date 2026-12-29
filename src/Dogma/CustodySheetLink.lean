import Dogma.CustodySharedClock





set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody.Shared
open Receipt Later Redress Redress.Cooperate ByPosition
open ByPosition.EarlyReceiptReference


inductive Identification where | printed | byEvent deriving DecidableEq, Repr

def annotate (mode : Identification) (d : DebtPaper) (e : Entry) (s : Sheet) :=
  match s.lines with
  | [l] =>
    if mode == Identification.byEvent && l.event == e.paid.uid && e.papers.original == some d &&
        l.original.isNone then
      {s with lines:=[{l with original:=some d.number}]}
    else s
  | _ => s

theorem printed (d e s) : annotate .printed d e s = s := by
  unfold annotate
  split <;> simp

theorem explicit (m d e s l) (q : s.lines = [l]) (k : Key) (h : l.original = some k) :
    annotate m d e s = s := by
  simp [annotate,q,h]

theorem fields (m d e s) :
    let t := annotate m d e s
    t.number = s.number ∧ t.sender = s.sender ∧ t.recipient = s.recipient ∧
    t.deal = s.deal ∧ t.debt = s.debt ∧ t.time = s.time ∧ t.face = s.face ∧
    t.lines.map (fun l => (l.event,l.amount)) = s.lines.map (fun l => (l.event,l.amount)) := by
  dsimp only [annotate]
  split
  · split <;> simp_all
  · simp

theorem linkedRow (f b s d e l) (q : s.lines = [l]) (k : l.event = e.paid.uid)
    (h : e.papers.original = some d) (n : l.original = none) :
    (∃ j ∈ (annotate .byEvent d e s).lines, Matches f b (annotate .byEvent d e s) j e) ↔
      Qualifies b e.paid ∧ e.paid.what.units = l.amount ∧ e.paid.time.through s.time = true ∧
      f.deal.issue.time.through d.atTime = true ∧ Issued b d e.paid.time := by
  simp [annotate,q,k,h,n,Matches]

def index (mode : Identification) (d : DebtPaper) (i : Input) (g : Meeting.Step) : Ledger :=
  {Meeting.append i g with sheets:=i.ledger.sheets ++ g.extra.map (annotate mode d g.item)}

theorem asWritten (d i g) : index .printed d i g = Meeting.append i g := by
  have e : annotate .printed d g.item = id := funext (printed d g.item)
  simp [index,e,Meeting.append]

theorem unchanged (m d i g) :
    (index m d i g).file = (Meeting.append i g).file ∧
    (index m d i g).entries = (Meeting.append i g).entries ∧
    (index m d i g).sheets.map Sheet.number = (Meeting.append i g).sheets.map Sheet.number := by
  refine ⟨rfl,rfl,?_⟩
  have q : Sheet.number ∘ annotate m d g.item = Sheet.number := funext fun s => (fields m d g.item s).1
  simp [index,Meeting.append,List.map_append,List.map_map,q]

theorem noSecond (u cs v m d i g r) (h : EarlyReceiptReference.inspect u cs v (index m d i g) = some r) :
    r.2.1 + r.2.2.1 = total i.ledger.entries + g.item.paid.what.units ∧
    r.2.1 + r.2.2.1 + r.1.left = r.1.original.units := by
  obtain ⟨s,j,k,ns⟩ := r
  obtain ⟨x,_,e,b,_,_,w,_⟩ := (EarlyReceiptReference.inspect_iff ..).mp h
  change j + k = total (i.ledger.entries ++ [g.item]) at w
  rw [Meeting.volume] at w
  exact ⟨w,by rw [w,e]; change total (i.ledger.entries ++ [g.item]) + s.left = _ at b
              rw [Meeting.volume] at b;exact b⟩

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody.Shared
