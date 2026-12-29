import Dogma.DocumentPortionDuty



set_option autoImplicit false
namespace Dogma.Personal.DocumentPortion
open Transfer Transfer.SuretyOutcome
open Papers.Listing (Sheet)
open Papers.Listing.Bundle (Packet filing packages inventory)
open OriginalReceipt (Report rule Usual)

def asOf (x : Input) (t : Moment) := {x with a := {x.a with cut := t}}

theorem bookAt (x t) : book (asOf x t) = book x := by
  have c : checks (asOf x t) = checks x := by
    unfold checks sideOK debtors otherCash priorCash
    simp only [asOf]
    cases x.other <;> rfl
  have enterSame (rs e) : enter (asOf x t) rs e = enter x rs e := by
    unfold enter line
    simp only [asOf]
    split
    · rfl
    cases x.other <;> rfl
  have same (rs ts) : walk (asOf x t) rs ts = walk x rs ts := by
    induction ts generalizing rs with
    | nil => rfl
    | cons e es ih => simp only [walk,enterSame,ih]
  unfold book
  rw [c,same]
  rfl

theorem atCut {x rs z} (h : Established x rs z) (t : Moment) :
    Established (asOf x t) rs z ↔ x.a.actual.time.through t = true := by
  constructor
  · exact fun g => (parties g.2).2.2.2.2.2
  intro time
  have history := (history_iff (asOf x t) rs).mp (by rw [bookAt]; exact (history_iff ..).mpr h.1)
  obtain ⟨n,d,u,⟨a,b,c,law⟩,m⟩ := h.2
  obtain ⟨i,s,active,k,j,g,_,other⟩ := law
  exact ⟨history,n,d,u,⟨a,b,c,i,s,active,k,j,g,time,other⟩,m⟩

theorem dutyAt {x rs z} (h : Established x rs z) (t v f es w) :
    (∃ r d, read (asOf x t) v f es w = some r ∧ r.previous = rs ∧ r.report.title = z ∧
      r.report.duty = some d) ↔ x.a.actual.time.through t = true ∧ Usual x.c .documents := by
  rw [← atCut h]
  constructor
  · rintro ⟨r,d,g,rfl,rfl,k⟩
    exact ⟨((read_iff ..).mp g).1,((due_iff ..).mp ⟨r,g,k⟩).2.1⟩
  rintro ⟨e,u⟩
  exact ⟨_,_,Option.map_eq_some'.mpr ⟨_,(transfer_iff ..).mpr e,rfl⟩,rfl,rfl,
    (obligation_iff e v _).mpr ⟨u,rfl⟩⟩

theorem before (x v f es w) (t : Moment) (earlier : t.earlier x.a.actual.time = true) :
    read (asOf x t) v f es w = none := by
  cases g : read (asOf x t) v f es w with
  | none => rfl
  | some r =>
    have vis : x.a.actual.time.through t = true := (parties ((read_iff ..).mp g).1.2).2.2.2.2.2
    rw [Moment.through_iff] at vis
    rw [Moment.before_iff] at earlier
    omega

def first (c : Cover) (a : Joint) : Input := ⟨c,a,none,[],.yes⟩
def tag (c : Cover) (ps : List Packet) : Acts := ⟨ps.map (Act.mk c.original.key),.yes⟩

theorem tag_eq (x ps) : packets (tag x.c ps) = ps ∧ own x (tag x.c ps) = ps := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    simp [packets,tag,own] at *
    exact ih

theorem emptyBook (c a) :
    book (first c a) = if OriginalReceipt.ready c a then some [] else none := by
  simp [book,checks,priorCash,sideOK,first,Trace.ordered,walk]

theorem firstTransfer (c a) : transfer (first c a) =
    (OriginalReceipt.transfer c a).map (fun z => ([],z)) := by
  unfold transfer OriginalReceipt.transfer
  rw [emptyBook]
  cases OriginalReceipt.ready c a
  · rfl
  have eq : convey c a [] = Transfer.Collateral.titleOf (OriginalReceipt.record c a) := by
    unfold convey current share balance posting left direct free OriginalReceipt.record
      OriginalReceipt.booked OriginalReceipt.cap Papers.Listing.Bundle.unpaid
    have zero (y : Option Nat) : (y.map (fun a => a)) = y := by cases y <;> rfl
    simp only [moved,spent,total,Nat.sub_zero,zero]
    rfl
  change ((convey c a []).bind fun z => some ([],z)) = _
  rw [eq]
  cases Transfer.Collateral.titleOf (OriginalReceipt.record c a) <;> rfl

def Apart (x : Input) (ps : List Packet) :=
  ∀ e ∈ packages x.c x.a ps, ∀ m ∈ priorCash x ++ otherCash x, e.uid ≠ m.uid

theorem checkTag (x v f ps) (sep : Apart x ps) :
    check x v f (tag x.c ps) = filing x.c x.a v f ps := by
  have h := (EventKeys.disjoint_iff ..).mpr sep
  simp only [check,(tag_eq x ps).1,h,Bool.and_true]
  simp [tag]

theorem noEarlier (x v f es w) (no : ∀ p, ¬ Earlier x es p) :
    pending x v f es w = Papers.Listing.Bundle.unissued x.c x.a v f (own x es) := by
  cases w with
  | perReceipt => rfl
  | retained =>
    unfold pending
    induction Papers.Listing.Bundle.unissued x.c x.a v f (own x es) with
    | nil => rfl
    | cons p ps ih =>
      have g : priorAct x es p = false := by
        cases h : priorAct x es p
        · rfl
        exact (no p ((prior_iff ..).mp h)).elim
      simp [g]; exact ih

theorem sameInventory (x v f ps w) (sep : Apart x ps)
    (no : ∀ p, ¬ Earlier x (tag x.c ps) p) :
    status x v f (tag x.c ps) w = inventory x.c x.a v f ps := by
  unfold status
  rw [checkTag x v f ps sep,noEarlier x v f _ w no,(tag_eq x ps).2]
  rfl

theorem firstRead (c a v f ps w) :
    (read (first c a) v f (tag c ps) w).map Answer.report = OriginalReceipt.read c a v f ps := by
  have sep : Apart (first c a) ps := by simp [Apart,priorCash,otherCash,first]
  have no : ∀ p, ¬ Earlier (first c a) (tag c ps) p := by simp [Earlier,first]
  have inv : status (first c a) v f (tag c ps) w = inventory c a v f ps :=
    sameInventory (first c a) v f ps w sep no
  simp only [read,firstTransfer,OriginalReceipt.read]
  cases OriginalReceipt.transfer c a with
  | none => rfl
  | some z =>
    change some {OriginalReceipt.report c a v f _ z with papers := status (first c a) v f (tag c ps) w}
      = some (OriginalReceipt.report c a v f ps z)
    rw [inv]
    rfl




theorem sameAmount {x rs z y} (h : Established x rs z)
    (old : OriginalReceipt.transfer x.c x.a = some y)
    (eq : z.successor.units = y.successor.units) (v f ps w) (sep : Apart x ps)
    (no : ∀ p, ¬ Earlier x (tag x.c ps) p) :
    y.held = z.held + moved x.c rs ∧
    z = {y with held := z.held} ∧
    (read x v f (tag x.c ps) w).map Answer.report =
      (OriginalReceipt.read x.c x.a v f ps).map (fun r => {r with title := z}) := by
  obtain ⟨sz,dz,tz,_,ez,_,bal,_⟩ := amounts h.2
  obtain ⟨sy,dy,ty,_,ey,_,_,_,n,d,balOld⟩ := OriginalReceipt.amounts old
  have dn : direct x.c x.a = n := (received_iff ..).mpr d
  have ss : z.successor = y.successor := by rw [sz,sy,← ez,← ey,eq]
  have dd := dz.trans dy.symm
  have tt := tz.trans ty.symm
  refine ⟨by omega,?_,?_⟩
  · cases z; cases y
    simp only [Result.mk.injEq]
    exact ⟨True.intro,ss,tt,dd⟩
  · rw [read,(transfer_iff ..).mpr h,OriginalReceipt.read,old]
    simp only [Option.map,answer,OriginalReceipt.report,OriginalReceipt.obligation,eq,dd,
      sameInventory x v f ps w sep no]

theorem noActs {x rs z y} (h : Established x rs z)
    (old : OriginalReceipt.transfer x.c x.a = some y)
    (eq : z.successor.units = y.successor.units) (v f w) :
    (read x v f ⟨[],.yes⟩ w).map Answer.report =
      (OriginalReceipt.read x.c x.a v f []).map (fun r => {r with title := z}) := by
  exact (sameAmount h old eq v f [] w (by simp [Apart,packages])
    (by simp [Earlier,tag])).2.2



theorem atPaymentDue {x rs z} (h : Established x rs z) (v f es w d) :
    (∃ r, read (asOf x x.a.actual.time) v f es w = some r ∧ r.report.duty = some d) ↔
    Usual x.c .documents ∧ d = mandate x v z.successor.units := by
  have t := (atCut h x.a.actual.time).mpr (by simp [Moment.through])
  have zt := (transfer_iff ..).mpr t
  rw [read,zt]
  simp only [Option.map,Option.some.injEq,exists_eq_left']
  exact obligation_iff t v d

end Dogma.Personal.DocumentPortion
