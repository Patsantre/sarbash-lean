import MixBOld



set_option autoImplicit false
namespace Mixed.B
open Life Life.Model Life.Ledger
open Obligations.Surety (Moment)

variable {i : Input} {a : Answer} {e : Event} {w n : Nat} {xs ys : List Event}
  {t : Terms} {p : Rules} {b v : Book}

theorem offset_at (all : Model.evaluate i = .ok a)
    (seq : visible i.raw = xs ++ e :: ys) (applied : e.fact = .offsetApplied w n) :
    let t := i.raw.terms
    let before := (Compare.B.totals t xs).left
    0 < n ∧ n ≤ before ∧ (debt ⟨t,e.day,xs⟩ i.rules).debtor w = some true ∧
      i.rules.offsetBy ≠ .unverified ∧
      (∃ s, s ≠ "" ∧ a.book.lookup e.id = some ⟨e,before,.offset w (signer t i.rules w) s⟩) ∧
      a.book.cost e.id .credited = n ∧ a.book.cost e.id .excess = 0 ∧
      amountAt a.book Line.offset e.id = n ∧ amountAt a.book Line.cash e.id = 0 ∧
      amountAt a.book (fun l => l.creditedBy .surety) e.id = 0 := by
  obtain ⟨u,v,f,past,step,_,hist,tag,post,id,_⟩ := at_event all seq
  simp only [Posted,applied] at tag
  obtain ⟨ok,s,rfl⟩ := tag
  have prev : u.remaining = (Compare.B.totals i.raw.terms xs).left :=
    congrArg Compare.B.Totals.left past.totals.external
  have role := ok.liable
  rw [hist] at role
  have reason : s ≠ "" := by
    obtain ⟨_,g,_,hf,hg⟩ := step_ok step.actual
    have same : g = .offset w (signer i.raw.terms i.rules w) s := by
      have one := congrArg Book.entries (hg.symm.trans post)
      have single : [Line.mk e u.remaining g] =
        [Line.mk e u.remaining (.offset w (signer i.raw.terms i.rules w) s)] := by
        have cancel (ls : List Line) (l r : List Line) (h : ls ++ l = ls ++ r) :
            l = r := by
          induction ls with
          | nil => exact h
          | cons _ _ ih => exact ih (List.cons.inj h).2
        exact cancel u.entries _ _ one
      exact congrArg Line.flow (List.cons.inj single).1
    intro empty
    rw [same,empty] at hf
    contradiction
  refine ⟨ok.positive,prev ▸ ok.fits,role,ok.mode,⟨s,reason,by rw [← prev];exact id.lookup⟩,
    ?_,?_,?_,?_,?_⟩
  all_goals
    first | exact id.paid.trans (by simp [Line.credited,Line.received,Line.cash,Line.offset,
        Line.amount,applied,Nat.min_eq_right ok.fits])
          | exact id.extra.trans (by simp [Line.excess,Line.received,Line.cash,Line.offset,
        Line.amount,applied,Nat.min_eq_right ok.fits,Nat.sub_eq_zero_of_le ok.fits])
          | exact (id.values _).trans (by simp [Line.cash,Line.offset,Line.amount,applied,
        Nat.min_eq_right ok.fits,Line.creditedBy])

def Signed (t : Terms) (r : OffsetBy) (w s : Nat) : Prop :=
  (r = .creditor ∧ s = t.creditor) ∨ (r = .counterparty ∧ s = w)

theorem signed (all : Model.evaluate i = .ok a)
    (mem : e ∈ visible i.raw) (fact : e.fact = .offsetApplied w n)
    {prior sender why} (read : a.book.lookup e.id = some ⟨e,prior,.offset w sender why⟩) :
    Signed i.raw.terms i.rules.offsetBy w sender := by
  obtain ⟨xs,ys,seq⟩ := Compare.A.split_mem mem
  obtain ⟨_,_,_,mode,⟨s,_,lookup⟩,_⟩ := offset_at all seq fact
  have eq := Option.some.inj (read.symm.trans lookup)
  have same : sender = signer i.raw.terms i.rules w :=
    (Flow.offset.inj (congrArg Line.flow eq)).2.1
  cases h : i.rules.offsetBy
  · contradiction
  · exact Or.inl ⟨rfl,by simp [same,signer,h]⟩
  · exact Or.inr ⟨rfl,by simp [same,signer,h]⟩

theorem cannot_mix {w₁ w₂ : Person} (d₁ : w₁ ≠ t.creditor) (d₂ : w₂ ≠ t.creditor) :
    ¬∃ r, Signed t r w₁ t.creditor ∧ Signed t r w₂ w₂ := by
  rintro ⟨r,one,two⟩
  rcases one with ⟨rfl,_⟩|⟨_,bad⟩
  · rcases two with ⟨_,bad⟩|⟨bad,_⟩
    · exact d₂ bad
    · contradiction
  · exact d₁ bad.symm

theorem offset_iff (row : Timeline.GoodAt t b.events e)
    (fact : e.fact = .offsetApplied w n) :
    (∃ v, step t (qualify p) b e = .ok v) ↔
      0 < n ∧ n ≤ b.remaining ∧ (debt (priorHistory t b e) p).debtor w = some true ∧
      p.offsetBy ≠ .unverified := by
  rw [← guard_iff row]
  simp only [Guard,fact]
  exact ⟨fun h => ⟨h.positive,h.fits,h.liable,h.mode⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

theorem remedy_idle {id off debit : Nat} {bar : Bool}
    (ok : step t (qualify p) b e = .ok v) (fact : e.fact = .remedies id off debit bar) :
    v = b.post e .unchanged ∧ Unchanged b v ∧
    ∀ k pool, v.reimbursed k pool = b.reimbursed k pool := by
  obtain ⟨_,f,cl,hf,rfl⟩ := step_ok ok
  have tag := posted cl hf
  simp only [Posted,fact] at tag
  subst f
  refine ⟨rfl,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals
    simp [Book.post,Book.cash,Book.offset,Book.received,Book.credited,Book.excess,
      Book.creditedBy,Book.suretyFor,Book.cost,Book.reimbursed,total_append,total,
      Line.creditedBy,Line.cost,Line.reimbursed,Line.amount,fact,Line.remaining,
      Line.credited,Line.excess,Line.received,Line.cash,Line.offset]
  intro i k; cases k <;> simp




structure Title where
  holder : Person
  face : Nat
  available : Moment
  deriving DecidableEq

structure Statement where
  title : Nat
  byWhom : Person
  declared : Nat
  received : Option Moment
  known : Moment
  reciprocal : Option Bool
  homogeneous : Option Bool
  termsMet : Option Bool
  allowed : Option Bool
  valid : Option Bool
  deriving DecidableEq

structure Papers where
  titles : Nat → Title
  notices : EventId → Option Statement


def Papers.read (d : Papers) (e : Event) : Option Statement := do
  let s ← d.notices e.id
  if (Compare.A.atEvent e).before s.known then none else some s

def draw (d : Papers) (k : Nat) (e : Event) : Nat :=
  match e.fact, d.read e with
  | .offsetApplied _ n, some s => if s.title = k then n else 0
  | _,_ => 0

def used (d : Papers) (k : Nat) : List Event → Nat
  | [] => 0
  | e::es => draw d k e + used d k es

def free (d : Papers) (k : Nat) (xs : List Event) :=
  (d.titles k).face - used d k xs

structure Evidence (t : Terms) (p : Rules) (d : Papers) (xs : List Event)
    (e : Event) (w n : Nat) (s : Statement) : Prop where
  paper : d.read e = some s
  mode : Signed t p.offsetBy w s.byWhom
  title : s.title ≠ t.debt
  holder : (d.titles s.title).holder = w
  available : (Compare.A.atEvent e).before (d.titles s.title).available = false
  service : ∃ date, s.received = some date ∧ (Compare.A.atEvent e).before date = false
  reciprocal : s.reciprocal = some true
  homogeneous : s.homogeneous = some true
  termsMet : s.termsMet = some true
  allowed : s.allowed = some true
  valid : s.valid = some true
  scope : n ≤ s.declared
  room : n ≤ free d s.title xs

def Documented (t : Terms) (p : Rules) (d : Papers) (es : List Event) : Prop :=
  ∀ xs e ys w n, es = xs ++ e :: ys → e.fact = .offsetApplied w n →
    ∃ s, Evidence t p d xs e w n s

theorem used_append (d : Papers) (k : Nat) (xs ys : List Event) :
    used d k (xs ++ ys) = used d k xs + used d k ys := by
  induction xs with
  | nil => simp [used]
  | cons e xs ih => simp [used,ih,Nat.add_assoc]

theorem title_limits {d : Papers} {es : List Event} (docs : Documented t p d es)
    (cut : es = xs ++ ys) (k : Nat) : used d k xs ≤ (d.titles k).face := by
  have go (rest left : List Event) (seq : es = left ++ (rest ++ ys))
      (prev : used d k left ≤ (d.titles k).face) :
      used d k (left ++ rest) ≤ (d.titles k).face := by
    induction rest generalizing left with
    | nil => simpa using prev
    | cons e tail ih =>
      have ok : used d k (left ++ [e]) ≤ (d.titles k).face := by
        rw [used_append,used,used,Nat.add_zero]
        cases fact : e.fact <;> try (simp [draw,fact,prev]; done)
        case offsetApplied w n =>
          obtain ⟨s,h⟩ := docs left e (tail ++ ys) w n seq fact
          have room := h.room
          unfold free at room
          simp only [draw,fact,h.paper]
          split
          · next eq => rw [eq] at room;omega
          · omega
      simpa [List.append_assoc] using ih (left ++ [e]) (by rw [List.append_assoc];exact seq) ok
  exact go xs [] cut (Nat.zero_le _)



theorem applied_bounds {d : Papers} {s : Statement}
    (ev : Evidence t p d xs e w n s) (fit : n ≤ b.remaining) :
    let available := free d s.title xs
    let k := Obligations.Setoff.availableAmount (some s.declared) 0
      [⟨0,available⟩] [⟨0,b.remaining⟩]
    n ≤ k ∧ (n = k ↔ n = b.remaining ∨ n = available ∨ n = s.declared) := by
  have room := ev.room
  have bound := ev.scope
  simp only [Compare.B.available_exact,Compare.B.extinguished,Money] at *
  omega

theorem unavailable {d : Papers} {s : Statement} (fact : d.notices e.id = some s)
    (later : (Compare.A.atEvent e).before s.known = true) : d.read e = none := by
  simp [Papers.read,fact,later]

theorem no_service_or_barred (book : Obligations.Discharge.Book String Nat)
    (notice : Obligations.Setoff.Notice Nat) (day : Moment)
    (block : notice.delivered = none ∨ notice.permitted day = some false) :
    (Obligations.Setoff.evaluate book [notice] day).map Obligations.Setoff.Result.entries = .ok [] := by
  rcases block with h|h
  · exact Obligations.Setoff.withoutDelivery book notice day h
  · exact Obligations.Setoff.barredNotice book notice day h

end Mixed.B
