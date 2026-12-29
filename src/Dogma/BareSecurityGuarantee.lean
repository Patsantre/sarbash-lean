import Dogma.BareSecurityBundle




set_option autoImplicit false
namespace Dogma.BareSecurity.Independent
open Guarantee
open Guarantee.Match (SideEntry MainEntry Link authorized recorded)
open Obligations.IndependentGuarantee (AssignmentClause)
set_option maxHeartbeats 1800000

structure Note where
  grant : Order
  edition : Assignee.Edition
  marks : List Certificate.Attestation

  side : SideEntry
  consentsComplete : Bool

def instrument (i : Note) := i.edition.document.text
def clause (i : Note) := i.edition.assignment
def facility (f : File) (i : Note) : Facility :=
  let g := instrument i
  ⟨g.id,g.parties.guarantor,g.parties.named,f.book.secured.b⟩

def edge (f : File) : Link := ⟨f.route.old,f.route.next,f.route.date⟩
def primary (f : File) : MainEntry := ⟨f.route.key,f.route.debtor,⟨f.route.id,edge f⟩⟩



def Reference (f : File) (i : Note) :=
  f.primary.terms.security = none ∨ f.primary.terms.security = some (instrument i).id

def issued (f : File) (i : Note) :=
  let g := instrument i
  ready f && issue .applicant g f.primary.b i.grant &&
  Certificate.examine (Certificate.fromEdition i.edition) g.parties.guarantor
    i.marks .yes == Certificate.Outcome.accepted &&
  Intake.applicable i.edition.document g i.edition.document.filing f.route.date &&
  g.issued.through f.route.date && decide (f.route.date.day ≤ g.last) &&
  g.id != f.primary.b.key && g.parties.guarantor != f.route.next &&
  (f.primary.terms.security == none || f.primary.terms.security == some g.id)

def Issued (f : File) (i : Note) :=
  let g := instrument i
  Live f ∧ issue .applicant g f.primary.b i.grant = true ∧
  Certificate.Verified (Certificate.fromEdition i.edition) g.parties.guarantor i.marks .yes ∧
  Intake.Left i.edition.document f.route.date ∧
  Intake.openWindow (some (Intake.inspect (Intake.original i.edition.document)
    (Intake.chronology i.edition.document silent f.route.date) f.route.date)) = true ∧
  g.issued.through f.route.date = true ∧ f.route.date.day ≤ g.last ∧
  g.id ≠ f.primary.b.key ∧ g.parties.guarantor ≠ f.route.next ∧ Reference f i

theorem issued_iff (f i) : issued f i = true ↔ Issued f i := by
  simp [issued,Issued,ready_iff,Certificate.verified_iff,Intake.effective,Reference,instrument,and_assoc]

theorem binding (f i) (h : Issued f i) :
    Bound f (facility f i) ∧ (instrument i).secured = f.route.key ∧
    (instrument i).parties.principal = f.route.debtor ∧ i.grant.contract = f.route.deal := by
  obtain ⟨l,u,_,_,_,_,_,d,n,_⟩ := h
  obtain ⟨_,_,distinct,_,_,k,c,p,a,_⟩ := (links ..).mp u
  obtain ⟨deal,key,debtor,old,_⟩ := l.2.2.2.2.1
  have name := a.symm.trans old
  exact ⟨⟨rfl,name,d,fun e => distinct (e.trans name.symm),n⟩,k.symm.trans key,
    p.symm.trans debtor,c.symm.trans deal⟩



def target (f : File) (i : Note) :=
  let y := i.side.change
  i.side.instrument == (instrument i).id && y.edge.origin == f.route.old &&
  y.edge.next != f.route.old && y.edge.next != f.route.debtor &&
  y.edge.next != (instrument i).parties.guarantor &&
  f.book.prior.all (fun e => e.uid != y.id)

def Target (f : File) (i : Note) :=
  let y := i.side.change
  i.side.instrument = (instrument i).id ∧ y.edge.origin = f.route.old ∧
  y.edge.next ≠ f.route.old ∧ y.edge.next ≠ f.route.debtor ∧
  y.edge.next ≠ (instrument i).parties.guarantor ∧
  ∀ e ∈ f.book.prior, e.uid ≠ y.id

theorem target_iff (f i) : target f i = true ↔ Target f i := by
  simp [target,Target,List.all_eq_true,and_assoc]

def consent (i : Note) :=
  let y := i.side.change
  ∃ a, i.side.assent = some a ∧ a.instrument = i.side.instrument ∧ a.deal = y.id ∧
    a.guarantor = (instrument i).parties.guarantor ∧ a.fromParty = y.edge.origin ∧
    a.toParty = y.edge.next ∧
    (⟨y.edge.stamp.day,y.edge.stamp.pos⟩ : Match.When).before a.effective = false

def Permission (i : Note) :=
  clause i = .withoutConsent ∨ clause i = .withConsent ∧ consent i

theorem permission_iff (i : Note) :
    authorized (instrument i) (clause i) i.side = true ↔
    i.side.instrument = (instrument i).id ∧ Permission i := Match.authorized_iff ..

def decidePair (f : File) (i : Note) : Option Finding :=
  if i.side.change.edge ≠ edge f then some .differentPair
  else if authorized (instrument i) (clause i) i.side then some .together
  else if clause i = .prohibited then some .noClause
  else if i.consentsComplete then some .consentRequired
  else none

def Pair (f : File) (i : Note) (a : Finding) :=
  (i.side.change.edge ≠ edge f ∧ a = .differentPair) ∨
  i.side.change.edge = edge f ∧
    ((Permission i ∧ a = .together) ∨
     (clause i = .prohibited ∧ a = .noClause) ∨
     (clause i = .withConsent ∧ ¬consent i ∧ i.consentsComplete = true ∧ a = .consentRequired))

theorem decidePair_iff (f i a) (h : Target f i) : decidePair f i = some a ↔ Pair f i a := by
  by_cases same : i.side.change.edge = edge f
  · simp only [decidePair,Pair,same,ne_eq,not_true_eq_false,if_false, false_and,
      false_or,true_and]
    have au := permission_iff i
    rw [and_iff_right h.1] at au
    cases e : authorized (instrument i) (clause i) i.side <;>
      rw [e] at au <;> cases c : clause i <;> by_cases k : consent i <;>
      cases i.consentsComplete <;> simp [Permission,c,k] at au ⊢ <;> exact eq_comm
  · simp [decidePair,Pair,same]
    exact eq_comm

def assess (f : File) (i : Note) : Request → Option Finding
  | .security k =>
    if issued f i && target f i && k == Evidence.yes && i.side.change.edge == edge f
    then some .isolated else none
  | .main s =>
    if issued f i && sold f s then some .mainAlone else none
  | .both s =>
    if issued f i && sold f s && target f i && f.route.id != i.side.change.id
    then decidePair f i else none

def Reading (f : File) (i : Note) (a : Finding) : Request → Prop
  | .security k => Issued f i ∧ Target f i ∧ k = .yes ∧
      i.side.change.edge = edge f ∧ a = .isolated
  | .main s => Issued f i ∧ Sold f s ∧ a = .mainAlone
  | .both s => Issued f i ∧ Sold f s ∧ Target f i ∧
      f.route.id ≠ i.side.change.id ∧ Pair f i a

theorem assess_iff (f i q a) : assess f i q = some a ↔ Reading f i a q := by
  cases q with
  | security k =>
    simp [assess,Reading,issued_iff,target_iff,and_assoc]
    exact fun _ _ _ _ => eq_comm
  | main s =>
    simp [assess,Reading,issued_iff,sold_iff,and_assoc]
    exact fun _ _ => eq_comm
  | both s =>
    simp only [assess,Reading]
    split
    · next h =>
      simp only [Bool.and_eq_true,issued_iff,target_iff,sold_iff,bne_iff_ne] at h
      obtain ⟨⟨⟨u,w⟩,j⟩,k⟩ := h
      rw [and_iff_right u,and_iff_right w,and_iff_right j,and_iff_right k,decidePair_iff f i a j]
    · next h =>
      simp only [Bool.and_eq_true,issued_iff,target_iff,sold_iff,bne_iff_ne] at h
      exact iff_of_false (by intro z; cases z) fun z => h ⟨⟨⟨z.1,z.2.1⟩,z.2.2.1⟩,z.2.2.2.1⟩

theorem together_iff (f i s) : assess f i (.both s) = some .together ↔
    Issued f i ∧ Sold f s ∧ Target f i ∧ f.route.id ≠ i.side.change.id ∧
      i.side.change.edge = edge f ∧ Permission i := by
  simp [assess_iff,Reading,Pair]

theorem isolatedLoss (f i k) (h : assess f i (.security k) = some .isolated) :
    access f.primary.b (facility f i) f.route.old =
      some ((instrument i).id,(instrument i).parties.guarantor) ∧
    (∀ p, access f.primary.b (moved f (facility f i)) p = none) ∧
    recorded (instrument i) f.route.date (clause i) [] [i.side] = false := by
  have b := ((assess_iff ..).mp h).1
  have r := loss f (facility f i) b.1 (binding f i b).1
  refine ⟨r.1,r.2.1,?_⟩
  cases e : recorded (instrument i) f.route.date (clause i) [] [i.side] with
  | false => rfl
  | true =>
    obtain ⟨⟨_,m,_⟩,_⟩ := Match.Title.linked _ _ _ _ _ i.side e (List.mem_cons_self ..)
    cases m



theorem histories (f i) (h : Issued f i) :
    recorded (instrument i) f.route.date (clause i) [primary f] [] = true ∧
    (recorded (instrument i) f.route.date (clause i) [primary f] [i.side] = true ↔
      i.side.change.edge = edge f ∧ i.side.instrument = (instrument i).id ∧ Permission i) := by
  obtain ⟨b,r,d,_⟩ := binding f i h
  have holder : (instrument i).parties.named = f.route.old := b.2.1
  obtain ⟨l,u,_,_,_,beginning,limit,_,other,_⟩ := h
  have three' : three (instrument i).parties = true := by
    obtain ⟨j,k,w,_⟩ := (links ..).mp u
    simp [three,j,k,w]
  obtain ⟨_,_,_,_,ne,n,_⟩ := l.2.2.2.2.1
  have reflex : f.route.date.through f.route.date = true := by simp [Moment.through]
  have valid : Match.paired (instrument i) f.route.date [(primary f).change] [] = true ∧
      (i.side.change.edge = edge f →
       Match.paired (instrument i) f.route.date [(primary f).change] [i.side.change] = true) := by
    constructor
    · simp [Match.paired,three',limit,beginning,Match.outside,Match.line,primary,edge,holder,d,
        Ne.symm n,Ne.symm other,ne,reflex,Match.together,Match.distinct,Many.distinct,Match.allocate,List.isEmpty]
    · intro same
      simp [Match.paired,three',limit,beginning,Match.outside,Match.line,primary,same,edge,holder,d,
        Ne.symm n,Ne.symm other,ne,reflex,Match.together,Match.distinct,Many.distinct,Match.allocate,List.isEmpty]
  have main : ∀ x ∈ [primary f], x.right=(instrument i).secured ∧
      x.debtor=(instrument i).parties.principal := by simp [primary,r,d]
  refine ⟨(Match.recorded_iff ..).mpr ⟨main,by simp,valid.1⟩,?_,?_⟩
  · intro e
    obtain ⟨⟨x,m,_,_,eq⟩,p⟩ := Match.Title.linked _ _ _ _ _ i.side e (List.mem_cons_self ..)
    simp at m
    subst x
    exact ⟨eq.symm,p⟩
  · rintro ⟨eq,k⟩
    apply (Match.recorded_iff ..).mpr
    exact ⟨main,by simpa using (permission_iff i).mpr k,valid.2 eq⟩

theorem recorded_iff (f i s) :
    assess f i (.both s) = some .together ↔
    Issued f i ∧ Sold f s ∧ Target f i ∧ f.route.id ≠ i.side.change.id ∧
      recorded (instrument i) f.route.date (clause i) [primary f] [i.side] = true := by
  rw [together_iff]
  exact and_congr_right fun h => and_congr_right fun _ => and_congr_right fun t =>
    and_congr_right fun _ => by rw [(histories f i h).2,and_iff_right t.1]


def deal (f : File) (i : Note) (s : Sale) : Match.Title.Deal :=
  ⟨f.primary,f.route,s.pact,s.permitted,i.grant,i.edition,i.side,i.marks⟩

theorem expected (f i s) :
    Match.Title.Spec.expected f.book (deal f i s) = current f := rfl




def AtTransfer (f : File) (i : Note) :=
  Intake.applicable i.edition.document (instrument i) i.edition.document.filing
    f.route.date = true ∧ (instrument i).id ≠ f.primary.b.key ∧ Reference f i

theorem fromVerified (f i s r a e t z p w) (atMove : AtTransfer f i)
    (h : Match.Title.Spec.verified f.book (deal f i s) r a e t = some (z,p,w)) :
    assess f i (.both s) = some .together := by
  obtain ⟨kn,tr,pr,eq,qt,run⟩ := (Match.Title.Spec.exactEntry ..).mp h
  obtain ⟨ti,zero,pay⟩ := (Match.Title.result ..).mp run
  obtain ⟨u,early,cut,ids,c⟩ := (Match.Title.title_iff ..).mp ti
  obtain ⟨_,cert,settled⟩ := (Certificate.steps ..).mp pay
  obtain ⟨_,path,_⟩ := (Assignee.settled_iff ..).mp settled
  have recd := ((Assignee.prior ..).mp path).1
  have sent : (deal f i s).source.date.through (Review.point a.main.sent) = true :=
    by simp [Moment.through,early]
  have side : Assignee.untilPaid (Match.Title.file (deal f i s)) e = [i.side] := by
    change _ = [(deal f i s).side]
    simp [Assignee.untilPaid,Match.Title.file,cut]
  have main : Assignee.untilSent (Match.Title.file (deal f i s)) a = [primary f] := by
    change _ = [Match.Title.entry (deal f i s)]
    simp [Assignee.untilSent,Match.Title.file,Match.Title.entry,sent]
  rw [side,main] at recd
  change recorded (instrument i) (Review.point a.main.sent) (clause i)
    [primary f] [i.side] = true at recd
  obtain ⟨⟨x,m,_,_,same⟩,addr,perm⟩ :=
    Match.Title.linked _ _ _ _ _ i.side recd (List.mem_cons_self ..)
  simp at m
  subst x
  change edge f = i.side.change.edge at same
  have both := ((Match.recorded_iff ..).mp recd).2.2
  obtain ⟨limit,_,_,out,_,chain,_⟩ := (Match.paired_iff ..).mp both
  have other : (instrument i).parties.guarantor ≠ f.route.next :=
    Ne.symm (out (primary f).change (List.mem_cons_self ..)).2
  have begin : (instrument i).issued.through f.route.date = true := by
    cases chain with | cons _ _ time _ _ => exact time
  have stop : f.route.date.day ≤ (instrument i).last := by
    change f.route.date.earlier (Review.point a.main.sent) = true at early
    rw [Moment.before_iff] at early
    omega
  have distinct : f.route.id ≠ i.side.change.id := by
    cases ids with
    | add no _ => exact fun bad => no (List.mem_cons.mpr (.inl bad))
  obtain ⟨_,_,mt,pos,ord,will,count,pass,split⟩ := c
  change Cession.Matches f.primary f.route at mt
  have live : Live f := by
    apply (ready_iff ..).mp
    simp only [ready,Bool.and_eq_true,beq_iff_eq,Trace.ordered_iff,List.all_eq_true,
      bne_iff_ne,Cession.matches_iff,decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨kn,tr⟩,fun y hy => ⟨(pr y hy).1,(pr y hy).2.1⟩⟩,eq⟩,mt⟩,pos⟩
  have reflex : f.route.date.through f.route.date = true := by simp [Moment.through]
  have changed : Cession.Change f.primary (event f s) f.route.date s.permitted z :=
    ⟨⟨f.route.date,rfl,reflex,reflex⟩,reflex,mt,pos,ord,will,count,pass,split⟩
  have sale : Sold f s := ⟨qt,z,changed,zero,(whole f s z qt changed).2⟩
  obtain ⟨_,_,left,win⟩ := (Intake.effective ..).mp atMove.1
  have issued' : Issued f i :=
    ⟨live,u,cert,left,win,begin,stop,atMove.2.1,other,atMove.2.2⟩
  have target' : Target f i := by
    simp only [Target,←same,edge]
    exact ⟨addr,trivial,Ne.symm mt.2.2.2.2.1,Ne.symm mt.2.2.2.2.2.1,Ne.symm other,
      fun y hy => (pr y hy).2.2.1⟩
  exact (together_iff ..).mpr ⟨issued',sale,target',distinct,same.symm,perm⟩



def Payment (f : File) (i : Note) (s : Sale) (r : Review.Inquiry) (a : Call.Request)
    (e : Item Ledger.Payment) (t : Moment) (p : Person) (w : Nat × Nat × Nat) :=
  (∀ y ∈ f.book.prior, y.uid ≠ a.main.demand ∧ y.uid ≠ e.uid) ∧
  f.route.date.earlier (Review.point a.main.sent) = true ∧
  i.side.change.edge.stamp.through e.time = true ∧
  EventKeys.Unique [f.route.id,i.side.change.id,a.main.demand,e.uid] ∧
  Certificate.settle (Certificate.fromEdition i.edition) i.marks .yes
    (Match.Title.file (deal f i s)) r a e t = some (p,w)



theorem verified_iff (f i s r a e t p w) (atMove : AtTransfer f i) :
    (∃ z, Match.Title.Spec.verified f.book (deal f i s) r a e t = some (z,p,w)) ↔
    assess f i (.both s) = some .together ∧ Payment f i s r a e t p w := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨fromVerified f i s r a e t z p w atMove h,?_⟩
    obtain ⟨_,_,pr,_,_,run⟩ := (Match.Title.Spec.exactEntry ..).mp h
    obtain ⟨ti,_,pay⟩ := (Match.Title.result ..).mp run
    obtain ⟨_,earlier,cut,ids,_⟩ := (Match.Title.title_iff ..).mp ti
    exact ⟨fun y hy => (pr y hy).2.2.2,earlier,cut,ids,pay⟩
  · rintro ⟨decision,prior,early,cut,ids,pay⟩
    obtain ⟨g,⟨q,z,c,zero,_⟩,target',_⟩ := (together_iff ..).mp decision
    obtain ⟨l,u,_⟩ := g
    have exactRight : f.primary = current f := by
      have h := (ready_iff ..).mpr l
      simp only [ready,Bool.and_eq_true,beq_iff_eq] at h
      exact h.1.1.2
    obtain ⟨kn,tr,pr,_⟩ := l
    refine ⟨z,(Match.Title.Spec.exactEntry ..).mpr ⟨kn,tr,?_,exactRight,q,
      (Match.Title.result ..).mpr ⟨(Match.Title.title_iff ..).mpr ⟨u,early,cut,ids,?_⟩,zero,pay⟩⟩⟩
    · intro y hy
      exact ⟨(pr y hy).1,(pr y hy).2,target'.2.2.2.2.2 y hy,prior y hy⟩
    · have reflex : f.route.date.through f.route.date = true := by simp [Moment.through]
      have sent : f.route.date.through (Review.point a.main.sent) = true :=
        by simp [Moment.through,early]
      exact ⟨⟨f.route.date,rfl,reflex,sent⟩,sent,c.2.2⟩

theorem proceeds (f i s r a e t z p w)
    (h : Match.Title.Spec.verified f.book (deal f i s) r a e t = some (z,p,w)) :
    z.acquired.b = acquired f ∧ z.acquired.b.units + paid f = f.book.secured.b.units ∧
    f.route.next = p ∧ e.what.beneficiary = p ∧ e.what.received = true ∧
    e.what.guarantor = (instrument i).parties.guarantor := by
  obtain ⟨_,_,_,_,q,run⟩ := (Match.Title.Spec.exactEntry ..).mp h
  obtain ⟨ti,_,pay⟩ := (Match.Title.result ..).mp run
  obtain ⟨_,_,_,_,c⟩ := (Match.Title.title_iff ..).mp ti
  obtain ⟨_,_,_,_,_,_,_,_,sp⟩ := c
  have bond : z.acquired.b = acquired f := by
    rw [← (Cession.split_iff ..).mpr sp]
    simp [Match.Title.transfer,deal,Cession.splitAt,Cession.count,acquired,Cession.replace] at q ⊢
    rw [q,Nat.min_self]
  obtain ⟨_,_,sum,holder,beneficiary⟩ := Match.Title.Spec.preserve _ _ _ _ _ _ _ _ _ h
  obtain ⟨_,_,_,_,_,_,_,_,_,received⟩ := Match.Title.sameHolder _ _ _ _ _ _ _ _ run
  obtain ⟨_,_,settled⟩ := (Certificate.steps ..).mp pay
  obtain ⟨_,_,_,_,_,bank,_⟩ := Assignee.rightParty _ _ _ _ _ _ _ settled
  rw [bond] at holder
  exact ⟨bond,sum,holder,beneficiary,received,bank⟩

end Dogma.BareSecurity.Independent

namespace Dogma.BareSecurity

inductive Security where
  | ordinary (facts : Ordinary.Inventory) (view : Cession.Bundle.Reading)
  | independent (facts : Independent.Note)

def assess (f : File) (b : Security) (q : Request) : Option Finding :=
  match b with
  | .ordinary i v => Ordinary.assess f i v q
  | .independent i => Independent.assess f i q


theorem isolation_iff (f b q) : assess f b q = some .isolated ↔
    q = .security .yes ∧
    match b with
    | .ordinary i _ => Ordinary.Listed f i true ∧ i.special = .no
    | .independent i => Independent.Issued f i ∧ Independent.Target f i ∧
        i.side.change.edge = Independent.edge f := by
  cases b <;> cases q <;>
    simp [assess,Ordinary.assess_iff,Ordinary.Distribution,Independent.assess_iff,
      Independent.Reading,Independent.Pair,and_left_comm,and_assoc,and_comm]

def facility (f : File) : Security → Facility
  | .ordinary i _ => Ordinary.facility i
  | .independent i => Independent.facility f i



theorem together_iff (f b q) : assess f b q = some .together ↔
    match b, q with
    | .ordinary i v, .main s =>
        Ordinary.Listed f i false ∧ Sold f s ∧ Cession.Bundle.Default v (Ordinary.focus i false).term
    | .ordinary i v, .both s =>
        Ordinary.Listed f i true ∧ Sold f s ∧ Cession.Bundle.Default v (Ordinary.focus i true).term
    | .independent i, .both s =>
        Independent.Issued f i ∧ Sold f s ∧ Independent.Target f i ∧
        f.route.id ≠ i.side.change.id ∧ i.side.change.edge = Independent.edge f ∧
        Independent.Permission i
    | _, _ => False := by
  cases b <;> cases q <;> simp [assess,Ordinary.assess_iff,Ordinary.Distribution,
    Independent.assess_iff,Independent.Reading,Independent.Pair]

theorem successor (f b q) (h : assess f b q = some .together) :
    (∃ s, (q = .main s ∨ q = .both s) ∧ Sold f s) ∧
    (acquired f).units + paid f = f.book.secured.b.units ∧
    (acquired f).basis = f.book.secured.b.basis ∧
    (acquired f).source = f.book.secured.b.source ∧
    (acquired f).debtor = f.route.debtor ∧
    access (acquired f) (moved f (facility f b)) f.route.next =
      some ((facility f b).key,(facility f b).provider) := by
  have data : (∃ s, (q = .main s ∨ q = .both s) ∧ Sold f s) ∧
      Live f ∧ Bound f (facility f b) := by
    rw [together_iff] at h
    cases b with
    | ordinary i v =>
      cases q with
      | security _ => exact False.elim h
      | main s => exact ⟨⟨s,.inl rfl,h.2.1⟩,h.1.1,(Ordinary.binding f i false h.1).1⟩
      | both s => exact ⟨⟨s,.inr rfl,h.2.1⟩,h.1.1,(Ordinary.binding f i true h.1).1⟩
    | independent i =>
      cases q with
      | security _ | main _ => exact False.elim h
      | both s => exact ⟨⟨s,.inr rfl,h.2.1⟩,h.1.1,(Independent.binding f i h.1).1⟩
  obtain ⟨s,l,g⟩ := data
  obtain ⟨sum,src,basis,d,_⟩ := balance f l
  exact ⟨s,sum,basis,src,d,(loss f _ l g).2.2.1⟩

end Dogma.BareSecurity
