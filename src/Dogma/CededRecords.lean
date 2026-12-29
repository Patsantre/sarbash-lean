import Dogma.CededRecordsTitle

set_option autoImplicit false
namespace Dogma.Cession.CededRecords
open Materials
open Obligations.IndependentGuarantee.Presentation (CopyForm)



structure Ref where
  material : Obligations.ClaimTransfer.Material Key
  issuer : Person
  dated : Moment
  edition : Key
  deriving DecidableEq

inductive Scope where
  | common (r : Right)
  | specific (l : Lot)
  deriving DecidableEq

inductive Role where
  | certifiesRight | significant | other
  deriving DecidableEq



structure Terms where
  key : Key := 0
  add : Bool := false
  extra : Option CopyForm := none
  due : Option Moment := none
  deriving DecidableEq

structure Line where
  ref : Ref
  scope : Scope
  role : Role
  terms : Terms := {}
  permitted : Bool := false
  condition390 : Bool := false
  deriving DecidableEq

structure Signature where
  lot : Lot
  ref : Ref
  terms : Terms
  who : Person
  made : Moment
  empowered : Bool
  deriving DecidableEq


structure Arrival where
  lot : Lot
  ref : Ref
  sender : Person
  recipient : Person
  form : Option CopyForm
  covers : Bool
  received : Moment
  known : Moment
  deriving DecidableEq

inductive Timing where
  | sameDeal | fromPassage
  deriving DecidableEq

structure File where
  g : Grant
  cut : Moment
  seen : Moment
  lines : List Line
  inventoryFull : Bool
  signs : List Signature
  log : List Arrival
  logFull : Bool
  timing : Timing
  post : Post := {}

abbrev File.lot (f : File) := f.g.lot

def linked (l : Lot) (a : Line) :=
  a.scope == .common l.r || a.scope == .specific l

def byRule (a : Line) :=
  match a.ref.material with
  | .document _ => a.role == Role.certifiesRight
  | .information _ => a.role == Role.significant

def Rule (a : Line) : Prop :=
  match a.ref.material with
  | .document _ => a.role = .certifiesRight
  | .information _ => a.role = .significant

theorem rule_iff (a) : byRule a = true ↔ Rule a := by
  unfold byRule Rule
  cases a.ref.material <;> simp

def endorses (l : Lot) (a : Line) (p : Person) (x : Signature) :=
  x.lot == l && x.ref == a.ref && x.terms == a.terms && x.who == p &&
    x.made.through l.m.date && x.empowered

def Signed (f : File) (a : Line) (p : Person) :=
  ∃ x ∈ f.signs, x.lot = f.lot ∧ x.ref = a.ref ∧ x.terms = a.terms ∧
    x.who = p ∧ x.made.through f.lot.m.date = true ∧ x.empowered = true

def agreed (f : File) (a : Line) :=
  a.permitted && f.signs.any (endorses f.lot a f.lot.m.old) &&
    f.signs.any (endorses f.lot a f.lot.m.next)

def Agreed (f : File) (a : Line) :=
  a.permitted = true ∧ Signed f a f.lot.m.old ∧ Signed f a f.lot.m.next

theorem both (f a) : agreed f a = true ↔ Agreed f a := by
  simp [agreed,Agreed,Signed,List.any_eq_true,endorses,and_assoc]

def required (f : File) (a : Line) :=
  linked f.lot a && (byRule a || (agreed f a && a.terms.add))

def Required (f : File) (a : Line) :=
  (a.scope = .common f.lot.r ∨ a.scope = .specific f.lot) ∧
    (Rule a ∨ Agreed f a ∧ a.terms.add = true)

theorem required_iff (f a) : required f a = true ↔ Required f a := by
  simp [required,Required,linked,rule_iff,both]



def forms (f : File) (a : Line) : List CopyForm :=
  match a.terms.extra with
  | some k => if agreed f a then Form.extend [.original] k else [.original]
  | none => [.original]

def need (f : File) (a : Line) : Need :=
  match a.ref.material with
  | .information i => ⟨.information i,[]⟩
  | .document i => ⟨.document i,forms f a⟩

theorem form_iff (f a k) :
    (forms f a).contains k = true ↔
      k = .original ∨ Agreed f a ∧ a.terms.extra = some k := by
  rw [← both]
  cases e : a.terms.extra with
  | none => simp [forms,e]; cases k <;> decide
  | some j =>
    cases h : agreed f a <;> simp only [forms,e,h] <;> cases j <;> cases k <;> decide

theorem information (f a i) (h : a.ref.material = .information i) :
    need f a = ⟨.information i,[]⟩ := by simp [need,h]



def clause (f : File) (a : Line) (i : Key) (k : CopyForm) : Form.Clause :=
  ⟨i,k,a.permitted,
    (f.signs.filter (fun x => x.lot == f.lot && x.ref == a.ref && x.terms == a.terms)).map
      (fun x => ⟨x.lot.m,x.who,i,k,x.made,x.empowered⟩)⟩

theorem sameForm (f a i k) : Form.agreed f.lot.m (clause f a i k) = agreed f a := by
  have one (p : Person) : Form.assents f.lot.m (clause f a i k) p ↔ Signed f a p := by
    simp only [Form.assents,clause,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨_,⟨x,⟨h,⟨⟨l,r⟩,t⟩⟩,rfl⟩,_,w,_,_,d,e⟩
      exact ⟨x,h,l,r,t,w,d,e⟩
    · rintro ⟨x,h,l,r,t,w,d,e⟩
      exact ⟨_,⟨x,⟨h,⟨⟨l,r⟩,t⟩⟩,rfl⟩,congrArg Lot.m l,w,rfl,rfl,d,e⟩
  apply Bool.eq_iff_iff.mpr
  rw [Form.both,one,one,both]
  rfl

theorem specify (f a i k) (d : a.ref.material = .document i) (u : a.terms.extra = some k) :
    need f a = Form.specify f.lot.m (clause f a i k) ⟨.document i,[.original]⟩ := by
  have w := Form.onePaper f.lot.m (clause f a i k) [.original]
  rw [sameForm] at w
  refine Eq.trans ?_ w.symm
  simp only [need,d,forms,u]
  rfl

def Arrival.row (x : Arrival) : Row :=
  {transfer := x.lot.m, right := x.lot.m.key, deal := x.lot.m.id,
   material := x.ref.material, fromParty := x.sender, toParty := x.recipient,
   form := x.form, coversContents := x.covers, received := some (Archive.clock x.received)}

def comparable (f : File) (a : Line) (x : Arrival) :=
  x.lot == f.lot && x.ref == a.ref && x.ref.dated.through x.received && x.received.through x.known &&
  x.known.through f.seen && (f.timing == .sameDeal || f.lot.m.date.through x.received)

def counts (f : File) (a : Line) (x : Arrival) :=
  comparable f a x && x.row.delivers f.lot.m f.lot.m.old (need f a) f.cut

def Medium (f : File) (a : Line) (x : Arrival) : Prop :=
  match a.ref.material with
  | .information _ => True
  | .document _ => x.form = some .original ∨
      ∃ k, x.form = some k ∧ Agreed f a ∧ a.terms.extra = some k

def Delivered (f : File) (a : Line) (x : Arrival) :=
  x.lot = f.lot ∧ x.ref = a.ref ∧ x.ref.dated.through x.received = true ∧
  x.received.through x.known = true ∧
  x.known.through f.seen = true ∧ (f.timing = .sameDeal ∨ f.lot.m.date.through x.received = true) ∧
  x.sender = f.lot.m.old ∧ x.recipient = f.lot.m.next ∧ x.covers = true ∧
  x.received.through f.cut = true ∧ Medium f a x

theorem through (d t : Moment) :
    (Archive.clock t).before (Archive.clock d) = false ↔ d.through t = true := by
  simp [Archive.clock,Obligations.Surety.Moment.before,Moment.through_iff]
  omega

theorem counts_iff (f a x) : counts f a x = true ↔ Delivered f a x := by
  simp only [counts,comparable,Delivered,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,and_assoc]
  apply and_congr_right
  intro l
  apply and_congr_right
  intro r
  have notEmpty : forms f a ≠ [] := by
    unfold forms
    cases a.terms.extra <;> cases agreed f a <;> simp [Form.extend,List.isEmpty]
  rw [Materials.adequate]
  unfold Medium
  cases e : a.ref.material <;> simp [Arrival.row,need,l,r,e,through,notEmpty,form_iff]
  cases x.form <;> simp

theorem exclusive {f g a b x} (u : counts f a x = true) (v : counts g b x = true) :
    f.lot = g.lot ∧ a.ref = b.ref := by
  have k := (counts_iff ..).mp u
  have j := (counts_iff ..).mp v
  exact ⟨k.1.symm.trans j.1,k.2.1.symm.trans j.2.1⟩




def closed (f : File) (a : Line) :=
  f.logFull && f.log.all fun x =>
    !(x.lot == f.lot && x.ref == a.ref && x.received.through f.cut) ||
    (x.ref.dated.through x.received && x.received.through x.known && x.known.through f.seen)

def Closed (f : File) (a : Line) :=
  f.logFull = true ∧ ∀ x ∈ f.log, x.lot = f.lot → x.ref = a.ref →
    x.received.through f.cut = true → x.ref.dated.through x.received = true ∧
      x.received.through x.known = true ∧ x.known.through f.seen = true

theorem closed_iff (f a) : closed f a = true ↔ Closed f a := by
  have step (b c : Bool) : (!b || c) = true ↔ (b = true → c = true) := by
    cases b <;> simp
  simp only [closed,Closed,Bool.and_eq_true,List.all_eq_true,step,beq_iff_eq,and_imp,and_assoc]

def handed (f : File) (a : Line) := f.log.filter (counts f a)

theorem handed_iff (f a x) : x ∈ handed f a ↔ x ∈ f.log ∧ Delivered f a x := by
  rw [handed,List.mem_filter,counts_iff]

def Given (f : File) (a : Line) := ∃ x ∈ f.log, Delivered f a x

def proved (f : File) (a : Line) := f.log.any (counts f a)

theorem proved_iff (f a) : proved f a = true ↔ Given f a := by
  simp [proved,Given,List.any_eq_true,counts_iff]

inductive Fate where
  | outside | delivered | pending | unverified
  deriving DecidableEq, Repr

def fate (f : File) (a : Line) : Fate :=
  if !required f a then .outside
  else if proved f a then .delivered
  else if closed f a then .pending else .unverified

theorem fate_iff (f a) :
    (fate f a = .outside ↔ ¬Required f a) ∧
    (fate f a = .delivered ↔ Required f a ∧ Given f a) ∧
    (fate f a = .pending ↔ Required f a ∧ ¬Given f a ∧ Closed f a) ∧
    (fate f a = .unverified ↔ Required f a ∧ ¬Given f a ∧ ¬Closed f a) := by
  rw [← required_iff,← proved_iff,← closed_iff]
  unfold fate
  cases required f a <;> cases proved f a <;> cases closed f a <;> decide

def unconfirmed (f : File) := f.lines.filter fun a => required f a && !proved f a

theorem unconfirmed_iff (f a) :
    a ∈ unconfirmed f ↔ a ∈ f.lines ∧ Required f a ∧ ¬Given f a := by
  simp [unconfirmed,List.mem_filter,← proved_iff,required_iff]



def legacy (f : File) (a : Line) :=
  pending .textual f.lot.m .transaction f.cut [need f a]
    ((f.log.filter (comparable f a)).map Arrival.row)

theorem legacy_iff {f : File} {s} (h : Acquired f.g f.cut s) (a : Line) :
    a ∈ unconfirmed f ↔ a ∈ f.lines ∧ Required f a ∧
      ∃ ns, legacy f a = some ns ∧ need f a ∈ ns := by
  have date : f.lot.m.date.through f.cut = true := h.2.2.2.1
  have event : (((f.log.filter (comparable f a)).map Arrival.row).any fun r =>
      r.delivers f.lot.m f.lot.m.old (need f a) f.cut) = proved f a := by
    apply Bool.eq_iff_iff.mpr
    simp only [proved,List.any_eq_true,List.mem_map,List.mem_filter,counts,Bool.and_eq_true]
    constructor
    · rintro ⟨_,⟨x,⟨i,c⟩,rfl⟩,ok⟩
      exact ⟨x,i,c,ok⟩
    · rintro ⟨x,i,c,ok⟩
      exact ⟨_,⟨x,⟨i,c⟩,rfl⟩,ok⟩
  rw [unconfirmed_iff,← proved_iff,legacy,task_iff]
  simp only [provider,Option.some.injEq,exists_eq_left',date,true_and,
    ← nobody,event,← Many.distinct_iff]
  simp [Many.distinct]

def coverage (f : File) : Evidence :=
  if f.inventoryFull && (unconfirmed f).isEmpty then .yes
  else if f.lines.any (fun a => fate f a == .pending) then .no else .unknown

theorem all_iff (f) : coverage f = .yes ↔
    f.inventoryFull = true ∧ ∀ a ∈ f.lines, Required f a → Given f a := by
  have full : (unconfirmed f).isEmpty = true ↔
      ∀ a ∈ f.lines, Required f a → Given f a := by
    have e (l : List Line) : l.isEmpty = true ↔ l = [] := by cases l <;> simp [List.isEmpty]
    simp [e,unconfirmed,List.filter_eq_nil,required_iff,← proved_iff]
  rw [← full,← Bool.and_eq_true]
  unfold coverage
  split
  · simp_all
  · rename_i h
    split <;> simp [h]

theorem lacking_iff (f) : coverage f = .no ↔
    ∃ a ∈ f.lines, Required f a ∧ ¬Given f a ∧ Closed f a := by
  have miss : f.lines.any (fun a => fate f a == .pending) = true ↔
      ∃ a ∈ f.lines, Required f a ∧ ¬Given f a ∧ Closed f a := by
    simp only [List.any_eq_true,beq_iff_eq,(fate_iff f _).2.2.1]
  rw [← miss]
  by_cases ok : coverage f = .yes
  · have h := ((all_iff f).mp ok).2
    rw [ok,miss]
    exact iff_of_false (by decide) (fun ⟨a,i,r,n,_⟩ => n (h a i r))
  · unfold coverage at *
    split at ok
    · contradiction
    rename_i u
    rw [if_neg u]
    split <;> simp_all

end Dogma.Cession.CededRecords
