import Dogma.PromiseMarkedCase




set_option autoImplicit false
namespace Dogma.Personal.Routes.JointPrincipal
open Promise Choice Tape

structure Parts where
  capital : Nat
  interest : Nat
  deriving DecidableEq, Repr

def Parts.total (x : Parts) := x.capital + x.interest

structure Case where
  cover : Cover
  packet : Packet
  interest : Nat
  special : Evidence

def Case.due (f : Case) : Parts := ⟨f.packet.debt.due,f.interest⟩
def Case.interestFile (f : Case) : Packet :=
  {f.packet with debt:={f.packet.debt with component:=.interest, due:=f.interest}}


def funded (f : Case) := f.cover.guaranty.totalPaymentLimit.all fun n =>
  decide (f.cover.spent + f.due.total ≤ n)

structure Opening (f : Case) : Prop where
  written : contract f.cover.guaranty.formation=true
  route : f.cover.guaranty.route=.solidary
  noException : f.special=.no
  defaultAt : f.packet.debt.file.defaultAt=some f.packet.due
  capital : f.packet.debt.component=.principal
  separate : f.cover.guaranty.id≠f.packet.debt.principal.key
  positive : 0<f.packet.debt.due
  accrued : 0<f.interest
  main : Within f.cover f.packet.debt f.packet.cut
  extra : Within f.cover f.interestFile.debt f.packet.cut
  funds : ∀ n, f.cover.guaranty.totalPaymentLimit=some n →
    f.cover.spent+f.due.total≤n

def ready (f : Case) :=
  contract f.cover.guaranty.formation && f.cover.guaranty.route==.solidary &&
  f.special==.no && f.packet.debt.file.defaultAt==some f.packet.due &&
  f.packet.debt.component==.principal && f.cover.guaranty.id != f.packet.debt.principal.key &&
  decide (0<f.packet.debt.due) && decide (0<f.interest) &&
  eligible (prepare f.cover f.packet.debt f.packet.cut) &&
  eligible (prepare f.cover f.interestFile.debt f.packet.cut) && funded f

theorem ready_iff (f) : ready f=true ↔ Opening f := by
  have fuel : funded f=true ↔ ∀ n, f.cover.guaranty.totalPaymentLimit=some n →
      f.cover.spent+f.due.total≤n := by
    cases h : f.cover.guaranty.totalPaymentLimit <;> simp [funded,h,Option.all]
  simp only [ready,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,
    within_iff,fuel,and_assoc]
  exact ⟨fun ⟨a,b,c,d,e,g,h,i,j,k,l⟩ => ⟨a,b,c,d,e,g,h,i,j,k,l⟩,
    fun ⟨a,b,c,d,e,g,h,i,j,k,l⟩ => ⟨a,b,c,d,e,g,h,i,j,k,l⟩⟩


theorem initial (f) (h : Opening f) :
    written f.cover f.packet .uncovered f.special=some [(.regular,some f.due.capital)] ∧
    written f.cover f.interestFile .uncovered f.special=some [(.regular,some f.due.interest)] := by
  have enough (x : DebtBalance) (le : x.due ≤ f.due.total) :
      amount (prepare f.cover x f.packet.cut) x.due = x.due := by
    cases v : f.cover.guaranty.totalPaymentLimit with
    | none => simp [amount,prepare,v]
    | some n =>
      have u := h.funds n v
      simp [amount,prepare,v]; omega
  have pay (x : DebtBalance) (w : Within f.cover x f.packet.cut)
      (pos : 0<x.due) (le : x.due≤f.due.total) :
      dueNow .regular .uncovered f.cover {f.packet with debt:=x}=some x.due := by
    rw [first]
    change ∃ u, recover f.cover x f.packet.cut=some u ∧ u.qty=x.due
    refine ⟨_,(recover_iff ..).mpr ⟨w,?_,rfl⟩,enough x le⟩
    rwa [enough x le]
  have a := pay _ h.main h.positive (Nat.le_add_right _ _)
  have b := pay _ h.extra h.accrued (Nat.le_add_left _ _)
  have sep : f.cover.guaranty.id≠f.packet.debt.file.debt.key := by
    rw [← h.main.2.2.2.2.2.1]; exact h.separate
  have choices : f.special.options=[false] := by rw [h.noException];rfl
  change dueNow .regular .uncovered f.cover f.packet=some _ at a
  change dueNow .regular .uncovered f.cover f.interestFile=some _ at b
  have good (k : Packet) (d : k.debt.file.defaultAt=some k.due)
      (e : f.cover.guaranty.id≠k.debt.file.debt.key)
      (g : f.cover.guaranty.id≠k.debt.principal.key) :
      written f.cover k .uncovered f.special=some [(.regular,dueNow .regular .uncovered f.cover k)] := by
    simp [written,choices,h.written,h.route,d,e,g,choose]
  rw [good f.packet h.defaultAt sep h.separate,good f.interestFile h.defaultAt sep h.separate,a,b]
  exact ⟨rfl,rfl⟩

inductive Side where | debtor | surety
  deriving DecidableEq, Repr



def title (f : Case) : Side → Bond
  | .debtor => f.packet.debt.principal
  | .surety =>
    let i := f.cover.guaranty
    ⟨i.id,f.packet.debt.principal.deal,i.id,.accessory,i.surety,i.creditor,
      .doAct,.money f.packet.debt.currency,f.due.total⟩

theorem titles (f) (h : Opening f) :
    (title f .debtor).key ≠ (title f .surety).key ∧
    (title f .debtor).debtor ≠ (title f .surety).debtor ∧
    (title f .debtor).creditor = (title f .surety).creditor ∧
    (title f .surety).basis=.accessory ∧
    ∀ s, (title f s).object=.money f.packet.debt.currency ∧ (title f s).conduct=.doAct := by
  obtain ⟨fo,_,_,_,_,b,_,_,m,d,c,_⟩ := h.main
  refine ⟨Ne.symm h.separate,?_,?_,rfl,?_⟩
  · simp only [title,b,d]; exact fo.1
  · simp only [title,b,c]
  intro s
  cases s
  · simp only [title,b];exact ⟨(m h.capital).2.1,(m h.capital).1⟩
  exact ⟨rfl,rfl⟩

inductive Doc where
  | ask (side : Side) (w : Writ) (q : Parts)
  | both (d : Writ) (x : Parts) (p : Writ) (y : Parts)
  | pay (side : Side) (receipt : Key) (money : Delivery) (q : Parts)
  deriving DecidableEq, Repr

abbrev Row := Item Doc

def demandOK (b : Bond) (w : Writ) (x : Parts) :=
  headed b w && w.sum==x.total && decide (0<w.sum)

def DemandOn (b : Bond) (w : Writ) (x : Parts) :=
  w.claimant=b.creditor ∧ w.respondent=b.debtor ∧ w.account=b.key ∧
  b.object=.money w.currency ∧ w.sum=x.total ∧ 0<w.sum

def directed (f : Case) (e : Row) :=
  match e.what with
  | .ask s w x => demandOK (title f s) w x
  | .both d x p y => demandOK (title f .debtor) d x && demandOK (title f .surety) p y
  | .pay s _ m x => (title f s).direct ⟨e.uid,e.deal,e.time,m⟩ && m.units==x.total

def Directed (f : Case) (e : Row) : Prop :=
  match e.what with
  | .ask s w x => DemandOn (title f s) w x
  | .both d x p y => DemandOn (title f .debtor) d x ∧ DemandOn (title f .surety) p y
  | .pay s _ m x => Qualifies (title f s) ⟨e.uid,e.deal,e.time,m⟩ ∧ m.units=x.total

theorem directed_iff (f e) : directed f e=true ↔ Directed f e := by
  cases h : e.what <;> simp [directed,Directed,h,demandOK,DemandOn,headed,direct_iff,and_assoc]

def visible (t : Moment) (es : List Row) := es.filter fun e => e.time.through t



def receipts : List Row → List (Item Row)
  | [] => []
  | e::es => match e.what with
    | .pay _ r _ _ => ⟨r,e.deal,e.time,e⟩ :: receipts es
    | _ => receipts es

theorem receipt_mem {es : List Row} {e : Row} {s r m q}
    (u : e ∈ es) (v : e.what=.pay s r m q) :
    Item.mk r e.deal e.time e ∈ receipts es := by
  induction es with
  | nil => cases u
  | cons a es ih =>
    rcases List.mem_cons.mp u with eq|u
    · subst a; simp [receipts,v]
    have k := ih u
    cases g : a.what <;> simp [receipts,g,k]

def checkRow (f : Case) (e : Row) :=
  e.deal==f.packet.debt.principal.deal && f.packet.cut.earlier e.time &&
    f.cover.guaranty.activeOn e.time.day && unassigned f.packet e.uid && directed f e

def Documented (f : Case) (e : Row) :=
  e.deal=f.packet.debt.principal.deal ∧ f.packet.cut.earlier e.time=true ∧
    f.cover.guaranty.activeOn e.time.day=true ∧ unassigned f.packet e.uid=true ∧ Directed f e

def audit (f : Case) (t : Moment) (es : List Row) :=
  ready f && f.packet.cut.through t && Trace.ordered es &&
    Trace.ordered (receipts es) && es.all (checkRow f)

structure Admitted (f : Case) (t : Moment) (es : List Row) : Prop where
  opening : Opening f
  cut : f.packet.cut.through t=true
  order : Trace.Admissible es
  refs : Trace.Admissible (receipts es)
  rows : ∀ e∈es, Documented f e

theorem audit_iff (f t es) : audit f t es=true ↔ Admitted f t es := by
  have row (e) : checkRow f e=true ↔ Documented f e := by
    simp [checkRow,Documented,directed_iff,and_assoc]
  simp only [audit,Bool.and_eq_true,ready_iff,Trace.ordered_iff,List.all_eq_true,row,and_assoc]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩

theorem sameReceipt {f t es} (h : Admitted f t es) {a b : Row}
    (u : a ∈ es) (v : b ∈ es) {s r m q s' m' q'}
    (x : a.what=.pay s r m q) (y : b.what=.pay s' r m' q') :
    a=b ∧ s=s' ∧ m=m' ∧ q=q' := by
  have eq : a=b := congrArg Item.what
    (Trace.unique_id h.refs (receipt_mem u x) (receipt_mem v y) rfl)
  subst b
  have z := Doc.pay.inj (x.symm.trans y)
  exact ⟨rfl,z.1,z.2.2⟩

theorem paidOn {f t es} (h : Admitted f t es) {e} (u : e ∈ es)
    {s r m q} (v : e.what=.pay s r m q) :
    m.forKey=(title f s).key ∧ m.giver=(title f s).debtor ∧
    m.recipient=(title f s).creditor ∧ m.object=.money f.packet.debt.currency ∧
    0<m.units ∧ m.units=q.capital+q.interest := by
  have a := (h.rows e u).2.2.2.2
  simp only [Directed,v,← direct_iff,Bond.direct,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,(titles f h.opening).2.2.2.2 s |>.1,and_assoc] at a
  exact a.2.2

end Dogma.Personal.Routes.JointPrincipal
