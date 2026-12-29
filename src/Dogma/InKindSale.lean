import Dogma.CessionClassification
import Dogma.CessionForward

set_option autoImplicit false






namespace Dogma.Cession.InKindSale
open Exchange (Entries)
open Obligations.ClaimTransfer (AtOld)

inductive Refusal where
  | absent
  | debtor
  | lawful
  | byCreditor
  deriving Repr, DecidableEq

structure File where
  sale : Exchange.File
  review : Exchange.Review
  cut : Moment
  prices : Entries
  article : Key
  goods : Entries
  defect : Bool
  refusal : Refusal
  sent : Nat
  retain : Bool
  conditional : Bool

def share (f : File) := splitAt f.sale.right f.sale.m f.sale.right.b.units
def debt (f : File) := (share f).acquired.b
def due (f : File) := (share f).acquired.terms.due


def count : Entries → Nat
  | [] => 0
  | p :: ps => p.what.units + count ps

def atOld (f : File) := count (f.goods.filter (fun p => p.what.recipient == f.sale.m.old))
def gap (f : File) := (debt f).units - count f.goods

def ledger (f : File) := Exchange.decideFile f.sale f.review .list f.cut f.cut f.prices []

theorem acquired_iff (f : File) (s : Share) :
    (ledger f).map Exchange.Report.title = some (.acquired s) ↔
    Exchange.valid f.sale f.cut f.prices = true ∧
    Exchange.answer f.sale f.review f.cut = .no ∧
    change f.sale.right (Exchange.proposal f.sale) f.cut true = some s := by
  have t : f.cut.through f.cut = true := by simp [Moment.through_iff]
  unfold ledger
  refine Option.map_eq_some.trans ?_
  constructor
  · rintro ⟨z,h,e⟩
    exact ⟨((Exchange.report_iff ..).mp h).1, (Exchange.title_iff _ _ _ _ _ _ _ _ _ h).mp e⟩
  · rintro ⟨a,b,c⟩
    have h := (Exchange.report_iff f.sale f.review .list f.cut f.cut f.prices [] _).mpr
      ⟨a,t,rfl⟩
    exact ⟨_,h,(Exchange.title_iff _ _ _ _ _ _ _ _ _ h).mpr ⟨b,c⟩⟩



def fault (f : File) : Option Warranty.Classification.Request := do
  let z ← ledger f
  match z.title with
  | .invalid _ | .invalidBarter =>
    some (Warranty.Classification.route f.sale.m .broad .context (.foundational f.review.ground))
  | _ => none

theorem fault_iff (f : File) (r : Warranty.Classification.Request) :
    fault f = some r ↔ Exchange.valid f.sale f.cut f.prices = true ∧
      f.review.about = f.sale.m ∧ f.review.contract = f.sale.contract ∧
      f.sale.m.date.through f.review.known = true ∧ f.review.known.through f.cut = true ∧
      f.review.failure = .yes ∧
      r = ⟨f.sale.m,f.sale.m.next,f.sale.m.old,.foundational f.review.ground,.invalid⟩ := by
  have t : f.cut.through f.cut = true := by simp [Moment.through_iff]
  have e := Exchange.failure_iff f.sale f.review f.cut
  simp only [and_assoc] at e ⊢
  have g : fault f = some r ↔ Exchange.valid f.sale f.cut f.prices = true ∧
      Exchange.answer f.sale f.review f.cut = .yes ∧
      r = Warranty.Classification.route f.sale.m .broad .context (.foundational f.review.ground) := by
    cases v : Exchange.valid f.sale f.cut f.prices <;>
      cases w : Exchange.answer f.sale f.review f.cut <;> cases o : f.sale.offer <;>
      simp [fault,ledger,Exchange.decideFile,t,v,Exchange.effects,w,o,eq_comm]
  rw [g,e]
  simp only [and_assoc]
  rfl

def valid (f : File) :=
  (debt f).conduct == .doAct && (debt f).object == .thing f.article &&
  f.sale.m.date.through (due f) && Trace.ordered f.goods &&
  Exchange.Box.separate f.sale f.prices f.goods &&
  f.goods.all (fun p => f.sale.m.date.earlier p.time && p.time.through f.cut &&
    p.time.through (due f) && ((debt f).direct p || f.sale.right.b.direct p)) &&
  decide (count f.goods ≤ (debt f).units ∧ f.sent ≤ atOld f) &&
  (!f.defect || decide (0 < count f.goods)) &&
  (f.refusal == .absent || decide (count f.goods < (debt f).units)) &&
  (f.refusal == .absent || f.refusal == .debtor || decide (count f.goods = 0))

def History (f : File) : Prop :=
  (debt f).conduct = .doAct ∧ (debt f).object = .thing f.article ∧
  f.sale.m.date.through (due f) = true ∧ Trace.Admissible f.goods ∧
  (∀ p ∈ f.goods, (∀ a ∈ f.prices, a.uid ≠ p.uid) ∧ p.uid ≠ f.sale.m.id) ∧
  (∀ p ∈ f.goods, f.sale.m.date.earlier p.time = true ∧ p.time.through f.cut = true ∧
    p.time.through (due f) = true ∧ (Qualifies (debt f) p ∨ Qualifies f.sale.right.b p)) ∧
  count f.goods ≤ (debt f).units ∧ f.sent ≤ atOld f ∧
  (f.defect = false ∨ 0 < count f.goods) ∧
  (f.refusal = .absent ∨ count f.goods < (debt f).units) ∧
  (f.refusal = .absent ∨ f.refusal = .debtor ∨ count f.goods = 0)

theorem valid_iff (f) : valid f = true ↔ History f := by
  simp [valid,History,Exchange.Box.separate,Trace.ordered_iff,List.all_eq_true,direct_iff,
    and_assoc,or_assoc]

def admitted (f : File) :=
  (ledger f).map Exchange.Report.title == some (.acquired (share f)) && valid f

def Admissible (f : File) :=
  Exchange.valid f.sale f.cut f.prices = true ∧
  Exchange.answer f.sale f.review f.cut = .no ∧ History f

theorem admitted_iff (f) : admitted f = true ↔ Admissible f := by
  rw [admitted,Bool.and_eq_true,beq_iff_eq,acquired_iff,valid_iff]
  constructor
  · exact fun ⟨⟨a,b,_⟩,c⟩ => ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨⟨a,b,Exchange.proposal_full _ _ ((Exchange.formed_iff ..).mp
      ((Bool.and_eq_true ..).mp a).1)⟩,c⟩

theorem bearer (f) (h : Admissible f) :
    change f.sale.right (Exchange.proposal f.sale) f.cut true = some (share f) ∧
    Content f.sale.right.b (debt f) ∧ (debt f).creditor = f.sale.m.next ∧
    (debt f).debtor = f.sale.m.debtor ∧ (share f).acquired.terms = f.sale.right.terms ∧
    (share f).prior.b.units = 0 ∧ fault f = none := by
  have a := (Exchange.formed_iff ..).mp ((Bool.and_eq_true ..).mp h.1).1
  refine ⟨Exchange.proposal_full _ _ a,((replace_iff f.sale.right.b _ .creditor f.sale.m.next).mp
    rfl).1,rfl,a.2.1.2.2.1,rfl,Nat.sub_self _,?_⟩
  cases k : fault f with
  | none => rfl
  | some z =>
    obtain ⟨_,p,q,u,v,w,_⟩ := (fault_iff ..).mp k
    have no := h.2.1
    rw [(Exchange.failure_iff ..).mpr ⟨p,q,u,v,w⟩] at no
    contradiction

theorem quantities (f) (h : History f) :
    count f.goods ≤ (debt f).units ∧ f.sent ≤ atOld f :=
  ⟨h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1⟩

theorem shortage_iff (f n) (h : History f) :
    gap f = n ↔ count f.goods + n = (debt f).units := by
  have a := (quantities f h).1
  unfold gap
  omega

def stock (f : File) : AtOld :=
  {credited := atOld f - f.sent, handedFromCredited := f.sent}

def forward (f : File) :=
  (stock f).owed (if f.retain then .retain else .all) 0

theorem forward_iff (f n) (h : History f) :
    forward f = n ↔ (f.retain = true ∧ n = 0) ∨
      (f.retain = false ∧ f.sent + n = atOld f) := by
  have a := (quantities f h).2
  unfold forward
  cases f.retain
  · rw [if_neg (by decide), (Bargains.total ..).1]
    simp [stock,AtOld.forwarded]
    omega
  · rw [if_pos rfl, (Bargains.total ..).2]
    simp [eq_comm]

def proper (f : File) := count f.goods == (debt f).units && !f.defect

theorem proper_iff (f) :
    proper f = true ↔ count f.goods = (debt f).units ∧ f.defect = false := by
  simp [proper]



def failed (f : File) :=
  decide ((due f).day < f.cut.day) && (f.refusal == .absent || f.refusal == .debtor) &&
  (decide (0 < gap f) || f.defect)

def Breach (f : File) :=
  (due f).day < f.cut.day ∧ (f.refusal = .absent ∨ f.refusal = .debtor) ∧
  (count f.goods < (debt f).units ∨ f.defect = true)

theorem failed_iff (f) : failed f = true ↔ Breach f := by
  simp [failed,Breach,gap,and_assoc]
  intros
  exact or_congr (by omega) Iff.rfl



def matured (f : File) := (Exchange.bill f.sale f.cut f.prices).map fun p =>
  if !f.conditional || proper f then p.matured else 0

theorem price_iff (f n) (pos : 0 < n) :
    matured f = some n ↔ ∃ p, Exchange.bill f.sale f.cut f.prices = some p ∧
    (f.conditional = false ∨ (count f.goods = (debt f).units ∧ f.defect = false)) ∧
    p.matured = n := by
  unfold matured
  refine Option.map_eq_some.trans ?_
  have eq : (!f.conditional) = true ↔ f.conditional = false := by simp
  simp only [Bool.or_eq_true,eq,proper_iff]
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  split
  · next h => simp only [h,true_and]
  · next h => simp only [h,false_and,iff_false]; omega

end Dogma.Cession.InKindSale
