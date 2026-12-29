import Dogma.OneRightOrigin





set_option autoImplicit false
namespace Dogma.RightReissue
open Backing Backing.Return Backing.Return.RetainedRight
open Cession (Right Share)
open Cession.Votes (Facts)

abbrev Event := Item Delivery

inductive Record where
  | grant (title : Right)
  | back (receipt : Key)
  deriving DecidableEq

structure Document where
  row : Event
  record : Record
  permission : Facts
  deriving DecidableEq

structure Book where
  link : Relation
  docs : List Document

structure Lot where
  receipt : Event
  held : Right
  deriving DecidableEq

abbrev Stock := Option Lot

def amount : Stock → Nat
  | none => 0
  | some l => l.held.b.units

def rest (l : Lot) (p : Share) : Stock :=
  if p.prior.b.units = 0 then none else some ⟨l.receipt,p.prior⟩



def lookup (b : Book) (e : Event) :=
  match b.docs.filter (fun d => d.row.uid == e.uid) with
  | [d] => if d.row = e then some (d.record,d.permission) else none
  | _ => none

def Unique (b : Book) (e : Event) (r : Record) (v : Facts) :=
  b.docs.filter (fun d => d.row.uid == e.uid) = [⟨e,r,v⟩]

theorem lookup_iff (b e r v) : lookup b e = some (r,v) ↔ Unique b e r v := by
  unfold lookup Unique
  cases b.docs.filter (fun d => d.row.uid == e.uid) with
  | nil => simp
  | cons a xs =>
    cases xs with
    | cons => simp
    | nil =>
      cases a with
      | mk x y z => by_cases h : x=e <;> simp [h]

def Division (x : Right) (e : Event) (v : Facts) (p : Share) :=
  e.what.object = .right x.b.key ∧ Cession.Matches x (movement x e) ∧
  0 < x.b.units ∧ x.char = .ordinary ∧
  Cession.Votes.Permitted x (movement x e) e.what.units v ∧
  Cession.Split x (movement x e) e.what.units p

def issueLot (b : Book) (e : Event) : Option Lot :=
  match lookup b e with
  | some (.grant x,v) => (shares x e v).map fun p => ⟨e,p.acquired⟩
  | _ => none

def release (b : Book) (l : Lot) (e : Event) : Option Share :=
  match lookup b e with
  | some (.back k,v) => if k = l.receipt.uid then shares l.held e v else none
  | _ => none

theorem issue_iff (b e l) : issueLot b e = some l ↔
    ∃ x v p, Unique b e (.grant x) v ∧ Division x e v p ∧ l = ⟨e,p.acquired⟩ := by
  have div (x v p) : Division x e v p ↔ shares x e v = some p := (shares_iff ..).symm
  simp only [← lookup_iff,div]
  unfold issueLot
  cases lookup b e with
  | none => simp
  | some z =>
    rcases z with ⟨r,v⟩
    cases r <;> simp [Option.map_eq_some',eq_comm (a:=l)]
    constructor
    · rintro ⟨p,h,g⟩; exact ⟨_,_,⟨rfl,rfl⟩,p,h,g⟩
    · rintro ⟨x,w,⟨rfl,rfl⟩,p,h,g⟩; exact ⟨p,h,g⟩

theorem release_iff (b l e p) : release b l e = some p ↔
    ∃ v, Unique b e (.back l.receipt.uid) v ∧ Division l.held e v p := by
  have div (v) : Division l.held e v p ↔ shares l.held e v = some p := (shares_iff ..).symm
  simp only [← lookup_iff,div]
  unfold release
  cases lookup b e with
  | none => simp
  | some z =>
    rcases z with ⟨r,v⟩
    cases r with
    | grant => simp
    | back k => by_cases h : k=l.receipt.uid <;> simp [h]

def step (b : Book) (s : Stock) (e : Event) : Option Stock :=
  if e.what.forKey ≠ b.link.main.key then some s else
  match s with
  | none => if (issue b.link.main).direct e then (issueLot b e).map some else none
  | some l => if b.link.main.direct e then (release b l e).map (rest l) else none

def Step (b : Book) (s : Stock) (e : Event) (t : Stock) :=
  (e.what.forKey ≠ b.link.main.key ∧ t=s) ∨
  match s with
  | none => Qualifies (issue b.link.main) e ∧
      ∃ x v p, Unique b e (.grant x) v ∧ Division x e v p ∧ t=some ⟨e,p.acquired⟩
  | some l => Qualifies b.link.main e ∧
      ∃ v p, Unique b e (.back l.receipt.uid) v ∧ Division l.held e v p ∧ t=rest l p

theorem step_iff (b s e t) : step b s e = some t ↔ Step b s e t := by
  by_cases key : e.what.forKey = b.link.main.key
  · cases s with
    | none =>
      by_cases h : Qualifies (issue b.link.main) e
      · simp [step,Step,key,direct_iff,h,Option.map_eq_some',issue_iff]
        constructor
        · rintro ⟨l,⟨x,v,p,a,d,rfl⟩,rfl⟩; exact ⟨x,v,p,a,d,rfl⟩
        · rintro ⟨x,v,p,a,d,rfl⟩; exact ⟨_,⟨x,v,p,a,d,rfl⟩,rfl⟩
      · simp [step,Step,key,direct_iff,h]
    | some l =>
      by_cases h : Qualifies b.link.main e
      · simp only [step,Step,key,ne_eq,not_true_eq_false,if_false,false_and,false_or,
          direct_iff,h,if_true,true_and,Option.map_eq_some',release_iff]
        constructor
        · rintro ⟨p,⟨v,a,d⟩,rfl⟩; exact ⟨v,p,a,d,rfl⟩
        · rintro ⟨v,p,a,d,rfl⟩; exact ⟨p,⟨v,a,d⟩,rfl⟩
      · simp [step,Step,key,direct_iff,h]
  · have left : ¬ Qualifies (issue b.link.main) e := fun h => key h.2.1
    have right : ¬ Qualifies b.link.main e := fun h => key h.2.1
    cases s <;> simp [Step,step,key,left,right,eq_comm]

def replay (b : Book) (s : Stock) : History → Option Stock
  | [] => some s
  | e :: es => (step b s e).bind fun t => replay b t es

inductive Chain (b : Book) : Stock → History → Stock → Prop
  | nil (s) : Chain b s [] s
  | cons {s e u es t} (a : Step b s e u) (z : Chain b u es t) : Chain b s (e::es) t

theorem replay_iff (b s es t) : replay b s es = some t ↔ Chain b s es t := by
  induction es generalizing s with
  | nil =>
    simp only [replay,Option.some.injEq]
    exact ⟨by rintro rfl; constructor,by intro h; cases h; rfl⟩
  | cons e es ih =>
    simp only [replay,Option.bind_eq_some,step_iff,ih]
    constructor
    · rintro ⟨u,a,z⟩; exact .cons a z
    · intro h; cases h with | cons a z => exact ⟨_,a,z⟩

theorem append (b s xs ys) :
    replay b s (xs++ys) = (replay b s xs).bind (fun u => replay b u ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => cases h : step b s a <;> simp [replay,h,ih]



def Title (b : Book) (l : Lot) :=
  Qualifies (issue b.link.main) l.receipt ∧
  0 < l.held.b.units ∧ l.held.b.units ≤ l.receipt.what.units ∧
  ∃ x v p, Unique b l.receipt (.grant x) v ∧ Division x l.receipt v p ∧
    l.held = {x with b:={x.b with creditor:=l.receipt.what.recipient,units:=l.held.b.units}}

def Tracked (b : Book) (es : History) (s : Stock) :=
  ∀ l, s=some l → l.receipt ∈ es ∧ Title b l

theorem provenance {b s xs t} (h : Chain b s xs t) (es : History)
    (start : Tracked b es s) (inc : ∀ e ∈ xs, e ∈ es) : Tracked b es t := by
  induction h with
  | nil => exact start
  | @cons s e u ys z a _ ih =>
    refine ih ?_ (fun i m => inc i (.tail _ m))
    rcases a with ⟨_,rfl⟩|a
    · exact start
    cases s with
    | none =>
      obtain ⟨q,x,v,p,j,d,rfl⟩ := a
      have eq := d.2.2.2.2.2.2.1
      intro l h
      cases h
      rw [eq]
      exact ⟨inc e (.head _),q,q.2.2.2,Nat.le_refl _,x,v,p,j,d,rfl⟩
    | some old =>
      obtain ⟨_,v,p,_,d,rfl⟩ := a
      obtain ⟨m,q,_,sz,x,w,g,j,c,id⟩ := start old rfl
      intro l h
      unfold rest at h
      split at h
      · contradiction
      rename_i pos
      cases h
      have eq := d.2.2.2.2.2.1
      refine ⟨m,q,Nat.pos_of_ne_zero pos,?_,x,w,g,j,c,?_⟩
      · rw [eq]; exact Nat.le_trans (Nat.sub_le ..) sz
      · rw [eq]; dsimp only
        conv => lhs; rw [id]

theorem origin {b xs l} (h : Chain b none xs (some l)) :
    l.receipt ∈ xs ∧ Title b l :=
  provenance h xs (by intro x a; contradiction) (fun _ a => a) l rfl

theorem noRepeat {xs ys : History} {x y : Event}
    (ord : Trace.Admissible (xs++ys)) (a : x ∈ xs) (z : y ∈ ys) : x.uid ≠ y.uid := by
  induction xs with
  | nil => cases a
  | cons e es ih =>
    cases ord with
    | cons _ _ tail sep =>
      rcases List.mem_cons.mp a with rfl | a
      · exact (sep y (Joint.append.mpr (.inr z))).1
      · exact ih tail a



theorem expired {b xs ys l} {i : Event} (ord : Trace.Admissible (xs++ys))
    (old : i ∈ xs) (closed : Chain b none xs none)
    (now : Chain b none (xs++ys) (some l)) : i.uid ≠ l.receipt.uid := by
  have u := (replay_iff ..).mpr now
  rw [append,(replay_iff ..).mpr closed] at u
  have z : Chain b none ys (some l) := (replay_iff ..).mp u
  exact noRepeat ord old (origin z).1

theorem remaining (l p) : amount (rest l p) = p.prior.b.units := by
  unfold rest; split <;> simp_all [amount]

theorem accountStep {b s e t} (h : Step b s e t)
    (ne : b.link.main.debtor ≠ b.link.main.creditor)
    {cut : Moment} (time : e.time.through cut = true) :
    amount s + credit (issue b.link.main) cut e = amount t + credit b.link.main cut e := by
  rcases h with ⟨k,rfl⟩ | h
  · have a : ¬Qualifies b.link.main e := fun j => k j.2.1
    have c : ¬Qualifies (issue b.link.main) e := fun j => k j.2.1
    simp [credit,direct_iff,a,c]
  cases s with
  | none =>
    obtain ⟨q,x,v,p,_,d,rfl⟩ := h
    have a : ¬Qualifies b.link.main e := fun j => ne (j.2.2.1.1.trans q.2.2.1.1.symm)
    simp [credit,time,direct_iff,q,a,amount,d.2.2.2.2.2.2.1]
  | some l =>
    obtain ⟨q,v,p,_,d,rfl⟩ := h
    have a : ¬Qualifies (issue b.link.main) e := fun j => ne (q.2.2.1.1.trans j.2.2.1.1.symm)
    have le := d.2.2.2.2.1.2.2.2.2.1
    rw [remaining,d.2.2.2.2.2.1]
    simp [credit,time,direct_iff,q,a,amount,Nat.sub_add_cancel le]

theorem conservation {b s xs t} (h : Chain b s xs t)
    (ne : b.link.main.debtor ≠ b.link.main.creditor)
    {cut : Moment} (seen : ∀ e ∈ xs, e.time.through cut = true) :
    amount s + volume (issue b.link.main) cut xs = amount t + volume b.link.main cut xs := by
  induction h with
  | nil => simp [volume]
  | @cons s e u es t a _ ih =>
    have k := accountStep a ne (seen e (.head _))
    have z := ih (fun i m => seen i (.tail _ m))
    change amount s + (credit _ _ e + volume _ _ es) =
      amount t + (credit _ _ e + volume _ _ es)
    omega

end Dogma.RightReissue
