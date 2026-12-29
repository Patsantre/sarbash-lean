import Dogma.CessionReceived




set_option autoImplicit false
namespace Dogma.Cession.Forward
abbrev Pay := Item Delivery

structure Remit where
  move : Move
  source : Key
  send : Pay
  deriving DecidableEq, Repr

structure Later where
  direct : Option Pay
  remit : Option Remit
  deriving DecidableEq, Repr

def dest (r : Right) (m : Move) := {r.b with creditor:=m.next}
def via (r : Right) (m : Move) := {dest r m with debtor:=m.old}
def rows (p : Pay) (u : Later) := p :: (u.direct.toList ++ u.remit.toList.map Remit.send)

def accepts (r : Right) (m : Move) (p : Pay) (u : Later) :=
  decide (p.what.units ≤ r.b.units) && Trace.ordered (rows p u) &&
    (rows p u).all (fun x => x.uid != m.id) &&
    u.direct.toList.all (dest r m).direct &&
    u.remit.toList.all fun w => w.move==m && w.source==p.uid &&
      (via r m).direct w.send && decide (w.send.what.units ≤ p.what.units)

def Justified (r : Right) (m : Move) (p : Pay) (u : Later) :=
  p.what.units ≤ r.b.units ∧ Trace.Admissible (rows p u) ∧
  (∀ x ∈ rows p u, x.uid ≠ m.id) ∧ (∀ x, u.direct=some x → Qualifies (dest r m) x) ∧
  ∀ w, u.remit=some w → w.move=m ∧ w.source=p.uid ∧ Qualifies (via r m) w.send ∧
     w.send.what.units ≤ p.what.units

theorem linked (r m p u) : accepts r m p u=true ↔ Justified r m p u := by
  cases u with | mk d w =>
    cases d <;> cases w <;>
      simp [accepts,Justified,Trace.ordered_iff,List.all_eq_true,direct_iff,and_assoc,Option.toList]

structure Account where
  initial : Mail.ReceiptLine
  cash : Nat
  inPerson : Nat
  byForward : Nat
  overDirect : Nat
  overForward : Nat
  alreadyPaid : Nat
  balance : Nat
  allocation : Evidence
  interval : Option (Nat × Nat)
  stillToSend : Option Nat
  deriving DecidableEq, Repr

def directAmt (u : Later) := (u.direct.map fun x => x.what.units).getD 0
def wired (u : Later) := (u.remit.map fun w => w.send.what.units).getD 0

def span (z : Mail.ReceiptLine) (f : Nat) (e : Evidence) : Option (Nat × Nat) :=
  let low := z.credited-f
  let high := z.credited+z.unapplied-f
  if z.unapplied=0 then some (low,low)
  else match e with
    | .yes => some (high,high)
    | .no => some (low,low)
    | .unknown => some (low,high)
    | .conflict => none

def definite (range : Option (Nat × Nat)) : Option Nat := do
  let (x,y) ← range
  guard (x=y)
  return x

theorem determinate (r n) : definite r=some n ↔ r=some (n,n) := by
  cases r with
  | none => simp [definite]
  | some p =>
    obtain ⟨x,y⟩ := p
    by_cases h : x=y
    · subst y; simp [definite,guard]
    · simp [definite,guard,h]
      exact fun u => fun g => h (u.trans g.symm)

def close (z : Mail.ReceiptLine) (u : Later) (e : Evidence) : Account :=
  let d := directAmt u
  let f := wired u
  let a := min d z.balance
  let b := min f z.credited
  let c := min (f-b) (z.balance-a)
  ⟨z,d+f,a,c,d-a,f-b-c,b,z.balance-a-c,e,span z f e,definite (span z f e)⟩

def audit (r : Right) (m : Move) (c : Basis) (a : Bool) (b : Mail.Box)
    (p : Pay) (u : Later) (e : Evidence) := do
  let z ← Mail.Fiction.onOld r m c a b p
  guard (accepts r m p u)
  return close z u e

theorem exact (r m c a b p u e out) :
    audit r m c a b p u e=some out ↔
    Mail.Fiction.onOld r m c a b p=some out.initial ∧ Justified r m p u ∧
      close out.initial u e=out := by
  cases h : Mail.Fiction.onOld r m c a b p with
  | none => simp [audit,h]
  | some z =>
    rw [audit,h,← linked]
    cases _v : accepts r m p u
    · simp [guard]
    · simp [guard]
      constructor
      · rintro rfl
        exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,w⟩
        exact w

theorem totals (r m c a b p u e out) (h : audit r m c a b p u e=some out) :
    out.initial.credited+out.inPerson+out.byForward+out.balance=r.b.units ∧
    out.cash=directAmt u+wired u ∧ directAmt u=out.inPerson+out.overDirect ∧
    wired u=out.alreadyPaid+out.byForward+out.overForward ∧
    out.initial.credited+out.initial.unapplied=p.what.units ∧
    out.alreadyPaid ≤ out.initial.credited ∧ out.byForward ≤ out.initial.unapplied := by
  obtain ⟨s,k,w⟩ := (exact ..).mp h
  have q := (Mail.Fiction.formal s).2.2.2.2.1
  have g := (Mail.Fiction.formal s).2.2.2.2.2.1
  have l : wired u ≤ p.what.units := by
    cases j : u.remit with
    | none => simp [wired,j]
    | some x => simpa [wired,j] using (k.2.2.2.2 x j).2.2.2
  generalize out.initial=z at w q g
  rw [← w]
  simp only [close]
  clear h s k w
  exact ⟨by omega,trivial,by omega,by omega,g,by omega,by omega⟩

theorem remainder (r m c a b p u e out n) (h : audit r m c a b p u e=some out) :
    out.stillToSend=some n ↔
    (out.initial.unapplied=0 ∧ n=out.initial.credited-wired u) ∨
    (out.initial.unapplied≠0 ∧
       ((e=.yes ∧ n=p.what.units-wired u) ∨ (e=.no ∧ n=out.initial.credited-wired u) ∨
        (e=.unknown ∧ p.what.units≤wired u ∧ n=0))) := by
  obtain ⟨s,_,w⟩ := (exact ..).mp h
  have g := (Mail.Fiction.formal s).2.2.2.2.2.1
  generalize out.initial=z at w g
  rw [← w]
  simp only [close,determinate]
  rw [← g]
  by_cases a : z.unapplied=0 <;> cases e <;> simp [a,span,eq_comm] <;> omega

theorem range_iff {r m c a b p u e out} (h : audit r m c a b p u e=some out) :
    out.allocation=e ∧ out.interval=span out.initial (wired u) e ∧
      ∀ n, out.stillToSend=some n ↔ out.interval=some (n,n) := by
  obtain ⟨_,_,w⟩ := (exact ..).mp h
  generalize out.initial=z at w
  rw [←w]
  exact ⟨rfl,rfl,fun n => determinate _ n⟩

theorem extremes {r m c a b p u out} (h : audit r m c a b p u .unknown=some out) :
    out.interval=some (out.initial.credited-wired u,p.what.units-wired u) ∧
    (out.stillToSend=some 0 ↔ p.what.units=wired u) := by
  obtain ⟨_,k,_⟩ := (exact ..).mp h
  have f : wired u ≤ p.what.units := by
    cases d : u.remit with
    | none => simp [wired,d]
    | some x => simpa [wired,d] using (k.2.2.2.2 x d).2.2.2
  have g := (totals _ _ _ _ _ _ _ _ _ h).2.2.2.2.1
  obtain ⟨_,v,y⟩ := range_iff h
  rw [y,v]
  by_cases i : out.initial.unapplied=0 <;> simp [span,i] <;> omega

theorem whenKnown {r m c a b p u e out n}
    (h : audit r m c a b p u e=some out) (k : Turn.amount out.initial e=some n) :
    out.stillToSend=some (n-wired u) := by
  apply (remainder _ _ _ _ _ _ _ _ _ _ h).mpr
  obtain ⟨_,_,_,_,g,_⟩ := totals _ _ _ _ _ _ _ _ _ h
  rcases (Turn.attributed ..).mp k with ⟨w,v⟩|⟨w,⟨e,v⟩|⟨e,v⟩⟩
  · exact .inl ⟨w,by omega⟩
  · exact .inr ⟨w,.inl ⟨e,by omega⟩⟩
  · exact .inr ⟨w,.inr (.inl ⟨e,by omega⟩)⟩

theorem onlyOnce (r m c a b p u e out) (h : audit r m c a b p u e=some out)
    (ok : Mail.Fiction.priorLetter b p.time m=false) :
    out.byForward=0 ∧ out.alreadyPaid=wired u ∧ out.overForward=0 := by
  obtain ⟨s,_,w⟩ := (exact ..).mp h
  obtain ⟨_,_,_,_,_,q,v⟩ := Mail.Fiction.formal s
  obtain ⟨_,_,_,_,_,l,_⟩ := (Mail.Fiction.record ..).mp s
  obtain ⟨_,_,_,k,_,_,y⟩ := totals _ _ _ _ _ _ _ _ _ h
  have j := ((exact ..).mp h).2.1.1
  simp [ok] at l
  simp [l, Nat.min_eq_right j] at v
  have p0 : out.byForward=0 := by omega
  have f : wired u ≤ p.what.units := by
    cases d : u.remit with
    | none => simp [wired,d]
    | some x => simpa [wired,d] using (((exact ..).mp h).2.1.2.2.2.2 x d).2.2.2
  have old : out.alreadyPaid=wired u := by
    generalize out.initial=z at w v
    rw [← w]
    exact Nat.min_eq_left (by omega)
  exact ⟨p0,old,by omega⟩
end Dogma.Cession.Forward
