import Dogma.CededRecords

set_option autoImplicit false
namespace Dogma.Cession.CededRecords
open Warranty
open Warranty.Additional (Term Act noticed found matchesTerm)

def deadline (f : File) (a : Line) :=
  if required f a && agreed f a then a.terms.due else none

def Due (f : File) (a : Line) (d : Moment) :=
  Required f a ∧ Agreed f a ∧ a.terms.due = some d

theorem deadline_iff (f a d) : deadline f a = some d ↔ Due f a d := by
  cases u : required f a <;> cases v : agreed f a <;>
    simp [deadline,Due,← required_iff,← both,u,v]

def inTime (f : File) (a : Line) (d : Moment) :=
  (handed f a).any fun x => x.received.through d

def Timely (f : File) (a : Line) (d : Moment) :=
  ∃ x ∈ f.log, Delivered f a x ∧ x.received.through d = true

theorem timely_iff (f a d) : inTime f a d = true ↔ Timely f a d := by
  simp [inTime,Timely,List.any_eq_true,handed_iff,and_assoc]



def lateAt (f : File) (a : Line) (d : Moment) : Evidence :=
  if !f.lot.m.date.through d || !f.cut.through f.seen then .conflict
  else if !d.earlier f.cut then .unknown
  else if inTime f a d then .no
  else if closed f a then .yes else .unknown

def late (f : File) (a : Line) := (deadline f a).map (lateAt f a)

def Missed (f : File) (a : Line) (d : Moment) :=
  f.lot.m.date.through d = true ∧ f.cut.through f.seen = true ∧
    d.earlier f.cut = true ∧ Closed f a ∧ ¬Timely f a d

theorem missed_iff (f a d) : lateAt f a d = .yes ↔ Missed f a d := by
  rw [Missed,← closed_iff,← timely_iff]
  unfold lateAt
  cases f.lot.m.date.through d <;> cases f.cut.through f.seen <;>
    cases d.earlier f.cut <;> cases inTime f a d <;> cases closed f a <;> decide

theorem late_iff (f a) :
    late f a = some .yes ↔ ∃ d, Due f a d ∧ Missed f a d := by
  simp only [late,← deadline_iff,← missed_iff]
  cases deadline f a <;> simp




def asTerm (f : File) (a : Line) (i : Key) (d : Moment) : Term :=
  ⟨f.lot.m,.contract a.terms.key,i,d⟩

def additional (f : File) (a : Line) : Option Term :=
  match a.ref.material with
  | .information _ => none
  | .document i =>
    if a.condition390 && f.timing == .fromPassage then
      (deadline f a).map (asTerm f a i)
    else none

def Condition (f : File) (a : Line) (r : Term) :=
  ∃ i d, a.ref.material = .document i ∧ a.condition390 = true ∧
    f.timing = .fromPassage ∧ Due f a d ∧ r = asTerm f a i d

theorem condition_iff (f a r) : additional f a = some r ↔ Condition f a r := by
  unfold additional Condition
  simp only [← deadline_iff]
  cases a.ref.material <;> cases a.condition390 <;> cases f.timing <;>
    cases deadline f a <;> simp <;> exact eq_comm

def project (r : Term) (x : Arrival) : Act :=
  ⟨r,x.sender,x.recipient,x.received,x.known⟩


def acts (f : File) (a : Line) (r : Term) :=
  (handed f a).map (project r)

theorem projected (f a r y) :
    y ∈ acts f a r ↔ ∃ x ∈ f.log, Delivered f a x ∧ project r x = y := by
  simp [acts,List.mem_map,handed_iff,and_assoc]

theorem match_iff {f a r} (h : Condition f a r) :
    (acts f a r).any (fun y => matchesTerm r y f.seen) = true ↔ Timely f a r.due := by
  obtain ⟨i,d,_,_,mode,_,rfl⟩ := h
  rw [← timely_iff,List.any_eq_true]
  unfold inTime
  rw [List.any_eq_true]
  have step (x : Arrival) (k : x ∈ handed f a) :
      matchesTerm (asTerm f a i d) (project (asTerm f a i d) x) f.seen = true ↔
      x.received.through d = true := by
    obtain ⟨_,_,_,dx,xs,t,g,n,_⟩ := ((handed_iff ..).mp k).2
    have start := t.resolve_left (by simp [mode])
    simp [matchesTerm,project,asTerm,g,n,start,dx,xs]
  constructor
  · rintro ⟨y,j,u⟩
    obtain ⟨x,k,rfl⟩ := List.mem_map.mp j
    exact ⟨x,k,(step x k).mp u⟩
  · rintro ⟨x,k,u⟩
    exact ⟨_,List.mem_map.mpr ⟨x,k,rfl⟩,(step x k).mpr u⟩

theorem sameAssessment {f a r} (h : Condition f a r) :
    noticed r f.cut f.seen (acts f a r) (closed f a) = lateAt f a r.due := by
  have eq := Bool.eq_iff_iff.mpr ((match_iff h).trans (timely_iff f a r.due).symm)
  have mv : r.move = f.lot.m := by obtain ⟨_,_,_,_,_,_,rfl⟩ := h; rfl
  unfold noticed lateAt
  rw [eq,mv]

def findings (f : File) (a : Line) : List Finding :=
  match additional f a with
  | some r => found r f.cut f.seen (acts f a r) (closed f a)
  | none => []

def grounds (f : File) (a : Line) :=
  defects f.lot.m (findings f a) f.cut.day f.seen.day [] false

theorem ground_iff (f a) :
    Concern.furtherPact a.terms.key ∈ grounds f a ↔
    (∃ i, a.ref.material = .document i) ∧ a.condition390 = true ∧
    f.timing = .fromPassage ∧ ∃ d, Due f a d ∧ Missed f a d := by
  unfold grounds findings
  cases e : additional f a with
  | none =>
    simp only [defects,List.filter_nil,List.map_nil,List.not_mem_nil,false_iff]
    rintro ⟨⟨i,k⟩,b,c,d,g,_⟩
    have impossible := (condition_iff f a (asTerm f a i d)).mpr ⟨i,d,k,b,c,g,rfl⟩
    rw [e] at impossible
    contradiction
  | some r =>
    have h := (condition_iff ..).mp e
    have matchRule := Additional.valid r f.cut f.seen (acts f a r) (closed f a) [] false
    rw [sameAssessment h,missed_iff] at matchRule
    obtain ⟨i,d,k,b,c,g,rfl⟩ := h
    refine matchRule.trans ⟨fun w => ⟨⟨i,k⟩,b,c,d,g,w⟩,?_⟩
    rintro ⟨_,_,_,u,p,w⟩
    have eq := Option.some.inj (g.2.2.symm.trans p.2.2)
    subst u
    exact w



structure Detail where
  lot : Lot
  item : Line
  under385 : Bool
  agreedHere : Bool
  task : Option Materials.Need
  status : Fate
  receipts : List Arrival
  due : Option Moment
  timely : Option Bool
  missed : Option Evidence
  condition : Option Term
  concerns : List Concern

def detail (f : File) (a : Line) : Detail :=
  ⟨f.lot,a,linked f.lot a && byRule a,linked f.lot a && agreed f a,
    if required f a then some (need f a) else none, fate f a,
    if required f a then handed f a else [],
    deadline f a,(deadline f a).map (inTime f a),late f a,additional f a,grounds f a⟩

theorem receipt_iff (f a x) : x ∈ (detail f a).receipts ↔
    Required f a ∧ x ∈ f.log ∧ Delivered f a x := by
  cases h : required f a <;> simp [detail,h,← required_iff,handed_iff]

structure Inventory where
  rows : List Detail
  unproved : List Line
  complete : Evidence

def readable (f : File) :=
  f.cut.through f.seen && Many.distinct (f.lines.map Line.ref)

def Readable (f : File) :=
  f.cut.through f.seen = true ∧ Many.Distinct (f.lines.map Line.ref)

def inventory (f : File) : Option Inventory :=
  if readable f then some ⟨f.lines.map (detail f),unconfirmed f,coverage f⟩ else none

theorem inventory_iff (f z) : inventory f = some z ↔
    Readable f ∧ z.rows = f.lines.map (detail f) ∧
    z.unproved = unconfirmed f ∧ z.complete = coverage f := by
  have e : readable f = true ↔ Readable f := by
    simp [readable,Readable,Many.distinct_iff]
  cases z
  cases h : readable f <;> simp [inventory,← e,h,eq_comm]

structure Report where
  share : Share
  forDebtor : Option Mail.WithoutLetter.Reply
  forBuyer : Option Inventory

def run (f : File) : Option Report :=
  (title f.g f.cut).map (fun s => ⟨s,debtor f.lot f.cut f.post,inventory f⟩)

theorem run_iff (f y) : run f = some y ↔ Acquired f.g f.cut y.share ∧
    y.forDebtor = debtor f.lot f.cut f.post ∧ y.forBuyer = inventory f := by
  cases y
  simp only [run,Option.map_eq_some',Report.mk.injEq,← title_iff]
  constructor
  · rintro ⟨_,h,rfl,rfl,rfl⟩
    exact ⟨h,rfl,rfl⟩
  exact fun ⟨h,a,b⟩ => ⟨_,h,rfl,a.symm,b.symm⟩



theorem rows_iff (f s z) :
    (∃ y, run f = some y ∧ y.share = s ∧ y.forBuyer = some z) ↔
    Acquired f.g f.cut s ∧ Readable f ∧ z.rows = f.lines.map (detail f) ∧
      z.unproved = unconfirmed f ∧ z.complete = coverage f := by
  rw [← inventory_iff]
  constructor
  · rintro ⟨y,h,rfl,e⟩
    have k := (run_iff ..).mp h
    exact ⟨k.1,k.2.2.symm.trans e⟩
  · rintro ⟨h,k⟩
    exact ⟨⟨s,_,_⟩,(run_iff ..).mpr ⟨h,rfl,rfl⟩,rfl,k⟩

theorem atLine (f s a) :
    (∃ y z, run f = some y ∧ y.share = s ∧ y.forBuyer = some z ∧ detail f a ∈ z.rows) ↔
    Acquired f.g f.cut s ∧ Readable f ∧ a ∈ f.lines := by
  constructor
  · rintro ⟨y,z,h,rfl,e,i⟩
    obtain ⟨ac,g,k,_⟩ := (rows_iff f y.share z).mp ⟨y,h,rfl,e⟩
    rw [k] at i
    obtain ⟨b,j,q⟩ := List.mem_map.mp i
    have same : b = a := congrArg Detail.item q
    exact ⟨ac,g,same ▸ j⟩
  · rintro ⟨ac,g,i⟩
    let z := Inventory.mk (f.lines.map (detail f)) (unconfirmed f) (coverage f)
    obtain ⟨y,h,x,e⟩ := (rows_iff f s z).mpr ⟨ac,g,rfl,rfl,rfl⟩
    exact ⟨y,z,h,x,e,List.mem_map.mpr ⟨_,i,rfl⟩⟩

theorem concern_iff (f s a) :
    (∃ y z, run f = some y ∧ y.share = s ∧ y.forBuyer = some z ∧
      detail f a ∈ z.rows ∧ Concern.furtherPact a.terms.key ∈ (detail f a).concerns) ↔
    Acquired f.g f.cut s ∧ Readable f ∧ a ∈ f.lines ∧
    (∃ i, a.ref.material = .document i) ∧ a.condition390 = true ∧
    f.timing = .fromPassage ∧ ∃ d, Due f a d ∧ Missed f a d := by
  rw [← ground_iff]
  constructor
  · rintro ⟨y,z,h,k,u,j,p⟩
    obtain ⟨ac,g,i⟩ := (atLine f s a).mp ⟨y,z,h,k,u,j⟩
    exact ⟨ac,g,i,p⟩
  · rintro ⟨ac,g,i,p⟩
    obtain ⟨y,z,h,k,u,j⟩ := (atLine f s a).mpr ⟨ac,g,i⟩
    exact ⟨y,z,h,k,u,j,p⟩

theorem complete_iff (f s) :
    (∃ y z, run f = some y ∧ y.share = s ∧ y.forBuyer = some z ∧ z.complete = .yes) ↔
    Acquired f.g f.cut s ∧ Readable f ∧ f.inventoryFull = true ∧
      ∀ a ∈ f.lines, Required f a → ∃ x ∈ f.log, Delivered f a x := by
  constructor
  · rintro ⟨y,z,h,rfl,e,c⟩
    obtain ⟨ac,g,_,_,k⟩ := (rows_iff f y.share z).mp ⟨y,h,rfl,e⟩
    exact ⟨ac,g,(all_iff ..).mp (k.symm.trans c)⟩
  · rintro ⟨ac,g,c⟩
    let z := Inventory.mk (f.lines.map (detail f)) (unconfirmed f) (coverage f)
    obtain ⟨y,h,x,e⟩ := (rows_iff f s z).mpr ⟨ac,g,rfl,rfl,rfl⟩
    exact ⟨y,z,h,x,e,(all_iff ..).mpr c⟩

theorem separate (f : File) :
    (run f).map Report.share = title f.g f.cut ∧
    (run f).map Report.forDebtor = (title f.g f.cut).map (fun _ => debtor f.lot f.cut f.post) := by
  unfold run
  cases title f.g f.cut <;> exact ⟨rfl,rfl⟩

theorem beforePassage (f : File) (early : f.cut.earlier f.lot.m.date = true) :
    run f = none := by
  cases h : run f with
  | none => rfl
  | some y =>
    have d : f.lot.m.date.through f.cut = true := ((run_iff ..).mp h).1.2.2.2.1
    rw [Moment.through_iff] at d
    rw [Moment.before_iff] at early
    omega




def saleLot (a : AuthorityThen.Sale) : Lot :=
  ⟨a.doc.right,a.doc.m,Holder.Document.choice a.doc,a.doc.rev⟩

def posted (f : File) (b : AuthorityThen.Book) (a : AuthorityThen.Sale) :=
  if saleLot a = f.lot ∧ a.votes = f.g.facts ∧ f.cut.through f.seen = true then
    (AuthorityThen.post b a f.seen).bind fun z =>
      (run f).map (fun y => (y,z.2))
  else none

theorem posted_iff (f b a y ys) : posted f b a = some (y,ys) ↔
    saleLot a = f.lot ∧ a.votes = f.g.facts ∧ f.cut.through f.seen = true ∧
    AuthorityThen.Posted b a f.seen y.share ys ∧ run f = some y := by
  simp only [posted,← AuthorityThen.post_iff]
  split
  · rename_i e
    simp only [e.1,e.2.1,e.2.2,true_and,Option.bind_eq_some,Option.map_eq_some',Prod.mk.injEq]
    constructor
    · rintro ⟨⟨s,zs⟩,k,_,u,rfl,rfl⟩
      have first := (AuthorityThen.post_iff ..).mp k
      obtain ⟨_,_,_,_,_,_,_,ch,_⟩ := first
      have sp : Split (saleLot a).r (saleLot a).m (saleLot a).c.quantity s := by
        have q := ch.2.2.2.2.2.2.2.2
        simp only [count,Holder.Document.choice,Nat.min_self] at q
        exact q
      rw [e.1] at sp
      have eq := (split_iff ..).mpr sp
      have eq' := (split_iff ..).mpr (portion ((run_iff ..).mp u).1).1
      have same := eq.symm.trans eq'
      rw [same] at k
      exact ⟨k,u⟩
    exact fun ⟨k,u⟩ => ⟨_,k,_,u,rfl,rfl⟩
  · rename_i k
    exact iff_of_false (by simp) (fun h => k ⟨h.1,h.2.1,h.2.2.1⟩)

end Dogma.Cession.CededRecords
