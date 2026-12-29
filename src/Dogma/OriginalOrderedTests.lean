import Dogma.OriginalOrdered
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered

theorem place {f xs es rs} (h : Flow f xs es rs)
    (pre : List (Entry × Report)) (e : Entry) (r : Report) (tail : List (Entry × Report))
    (atRow : es.zip rs = pre ++ (e,r)::tail)
    {k} (back : r.delivered = some k) (p) (m : p ∈ tail) :
    (p.2.mentioned = some k → ∃ t, r.atReply = some t ∧ p.1.paid.time.earlier t = true) ∧
     p.2.handed ≠ some k ∧ p.2.delivered ≠ some k ∧ p.2.claimed ≠ some k := by
  induction h generalizing pre with
  | nil =>
    cases pre <;> cases atRow
  | cons _ s _ ih =>
    cases pre with
    | nil =>
      simp only [List.nil_append,List.zip_cons_cons,List.cons.injEq,Prod.mk.injEq] at atRow
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := atRow
      exact s _ (.inl back) p m
    | cons u us =>
      exact ih us (List.cons.inj atRow).2


theorem once {a x} (ok : check a = some x)
    (pre : List (Entry × Report)) (e : Entry) (r : Report) (tail : List (Entry × Report))
    (atRow : a.entries.zip x.reports = pre ++ (e,r)::tail)
    {k} (back : r.delivered = some k) (p) (m : p ∈ tail) :
    p.2.delivered ≠ some k ∧ (p.2.mentioned = some k →
      ∃ t, r.atReply = some t ∧ p.1.paid.time.earlier t = true) := by
  have w := place ((check_iff ..).mp ok).2.1 pre e r tail atRow back p m
  exact ⟨w.2.2.1,w.1⟩

namespace Trials

def tm (n : Nat) : Moment := ⟨1,n⟩
def loanFile (cut : Nat) : File :=
  ⟨⟨some ⟨8,7,tm 0,⟨20,10,1,100⟩⟩,8,⟨1,7,tm 1,⟨8,20,10,.money 1,100⟩⟩⟩,
    .exactAmount,⟨.last,.always⟩,tm cut⟩
def six : Receipt.DebtPaper := ⟨6,8,10,20,tm 1⟩
def payAt (id amount time : Nat) : Item Delivery := ⟨id,7,tm time,⟨8,10,20,.money 1,amount⟩⟩
def askAt (id time : Nat) : Receipt.Address := ⟨8,id,10,20,tm time⟩
def fromK (id time : Nat) : Receipt.Address := ⟨8,id,20,10,tm time⟩
def entry (id amount time : Nat) : Entry :=
  ⟨payAt id amount time,⟨some (askAt id time),some six,true⟩,none⟩
def a37 := entry 2 37 2
def a43 := entry 3 43 4
def a63 := entry 3 63 4
def receiptAt (id amount time : Nat) : Receipt.Reply :=
  ⟨fromK id time,some amount,false,none⟩
def backAt (id time : Nat) (inscription : Option Nat) (real := true) : Receipt.Reply :=
  ⟨fromK id time,none,false,some ⟨6,real,inscription⟩⟩
def bookAt (t : Nat) (es : List Entry) : Ledger := ⟨loanFile t,es,[]⟩
def state (a : Ledger) (v := Later.When.atReceipt) :=
  (Ordered.check a).map fun x =>
    let rows := a.entries.zip x.reports
    ((status v a x).left,
     (rows.filter fun z => (pending v a x.base z.1 z.2).signed).map (fun z => z.1.paid.what.units),
     x.reports.map Report.delivered)

def pair (u := a37) (v := a43) (cut := 6) := bookAt cut [u,v]
def firstBack (t : Nat) (real := true) := {a37 with answer:=some (backAt 2 t (some 37) real)}
def togetherAt (t : Nat) : Entry :=
  {a37 with answer:=some {receiptAt 2 37 t with returned:=some ⟨6,true,none⟩}}

theorem change :
    OriginalTrack.check (pair (firstBack 5) a63 5) = none ∧
    state (pair (firstBack 5) a63 4) = some (0,[37,63],[none,none]) ∧
    state (pair (firstBack 5) a63 5) = some (0,[63],[some 6,none]) ∧
    state (pair (togetherAt 5) a63 5) = some (0,[63],[some 6,none]) ∧
    state (pair {a37 with answer := some (backAt 2 5 none)} a63 5) =
      some (0,[37,63],[some 6,none]) := by
  repeat' first | apply And.intro | rfl

theorem refuses :
    state (pair (firstBack 3) a63 5) = none ∧
    state (pair (firstBack 4) a63 5) = none ∧
    state (pair (firstBack 5) {a63 with answer := some (backAt 3 6 (some 63))} 6) = none ∧
    state (pair (firstBack 6) {a63 with answer := some (backAt 3 5 (some 63))} 6) = none ∧
    state (pair (firstBack 5) {a63 with answer := some (receiptAt 3 63 6)} 6) =
      some (0,[],[some 6,none]) := by
  repeat' first | apply And.intro | rfl

theorem three :
    state (bookAt 8 [firstBack 7,a43,entry 4 20 6]) =
      some (0,[43,20],[some 6,none,none]) ∧
    state (bookAt 8 [firstBack 5,a43,entry 4 20 6]) = none ∧
    state (bookAt 8 [firstBack 7,a43,entry 4 21 6]) = none := by
  exact ⟨rfl,rfl,rfl⟩

end Trials
end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered
