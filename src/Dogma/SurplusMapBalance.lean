import Dogma.SurplusMapReview
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

namespace Dogma.Repeat.ReturnBeforeExpense.SurplusMap
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense distinct Unique)
open Inbox.Bases
open TwoReturns (main priorMarks Interpretation)

variable {i : Request} {z : Integrated.Report} {v : Variant} {w : Version}

theorem onePlan (h : Valid i z v) :
    ∃ π, Integrated.evaluate (main i.file) strict=.ok z ∧
      PlanCheck.Compatible z.answer π ∧ PlanCheck.Across (main i.file).input z.answer π ∧
      v.base.plan.course≠[] ∧
      v.base.plan.course.map Series.origin=Series.sources z v.base.duty.duty ∧
      ∀ a ∈ v.base.plan.course, ∀ b ∈ v.base.plan.course, Series.origin a≠Series.origin b →
        ∀ m ∈ a.history.actual.payments, ∀ n ∈ b.history.actual.payments,
          m.payment≠n.payment ∧ (i.file.question.unit=.together → m.path=n.path) := by
  obtain ⟨π,_,q,k,l,_,_,_,ne,x,y,_⟩ := Inbox.sameBook h.opening
  exact ⟨π,q,k,l,ne,x.trans y,fun _ a _ b p _ j _ u => Inbox.onceOnly h.opening a b p j u⟩

theorem reconciled (h : Valid i z v) :
    ReimbursementCost.Reconciled (basis i.file) v.base.duty (table i.file v.base) := by
  cases v with
  | ordinary w => exact h.entire.2.1
  | paired x => obtain ⟨_,_,_,_,_,g⟩ := h.entire; exact g.1

theorem costs (h : Valid i z v) {x : Item} (m : x ∈ (table i.file v.base).items) :
    ReimbursementCost.Aligned (basis i.file) (table i.file v.base) x ∧
    x.event.regained=0 ∧ x.event.received=expense i.file.book x.event.source := by
  have a := (reconciled h).2.2.2.1 x m
  have e := (ReimbursementCost.equal_iff h.basics.1 x.event.source).mpr
    (fun r j _ => h.basics.2.1 r j)
  exact ⟨a,a.2.2.2.2.2.2.2.2,a.2.2.2.2.2.2.1.trans e.symm⟩


theorem identity (h : Valid i z v) (j : EventId) :
    Separate.cash (main i.file) j .refund + Separate.remainder (main i.file) z j =
    capacity z.answer.principal j := by
  obtain ⟨⟨_,a,b,_⟩,_⟩ := (Inbox.accepted_iff ..).mp h.opening
  exact Separate.identity (v:=.separate) (k:=.certified) ⟨a,b⟩ j

theorem balances_iff (h : Valid i z v) (j n p r : Nat) :
    Balance.mk j n p r ∈ (display i.file z v).own ↔
    ∃ l, Source i.file z l ∧ l.event.id=j ∧ n=l.amount-l.prior ∧
      p=Separate.cash (main i.file) j .refund ∧ p+r=n := by
  have key (l : Entry) (u : Source i.file z l) :
      l.amount-l.prior=capacity z.answer.principal l.event.id := by
    obtain ⟨_,_,_,eq,c,_⟩ := h.sources.2.2.2.2.1 _ u
    rw [←eq]; exact c
  change _ ∈ balances i.file z ↔ _
  rw [balances,List.mem_map]
  constructor
  · rintro ⟨k,m,e⟩
    obtain ⟨l,a,rfl⟩ := (listed_iff ..).mp m
    cases e
    exact ⟨l,a,rfl,(key l a).symm,rfl,identity h _⟩
  · rintro ⟨l,a,rfl,rfl,rfl,b⟩
    have q := identity h l.event.id
    rw [key l a] at b
    have eq := Nat.add_left_cancel (q.trans b.symm)
    exact ⟨_,(listed_iff ..).mpr ⟨l,a,rfl⟩,by rw [key l a,←eq]; rfl⟩

theorem allSources (h : Valid i z v) :
    ((display i.file z v).own.map Balance.source)=ids i.file z ∧
    Unique (fun j => j) (ids i.file z) := by
  refine ⟨?_,h.sources.2.2.2.1⟩
  change ((ids i.file z).map (balance i.file z)).map Balance.source=_
  rw [List.map_map]
  exact List.map_id _

def rules (d : Dossier) := (main d).input.story.rules



theorem details (h : Valid i z v) {m : Model.Recourse} (mem : m ∈ priorMarks i.file) :
    m.path=.refund ∧
    (rules i.file).reimbursements.filter (fun n => n.payment==m.payment)=[m] ∧
    ∃ l e, Source i.file z l ∧ l.event.id=m.source ∧ e ∈ i.file.events ∧
      Stamped i.file m e ∧ e ∈ returns (main i.file).input ∧
      marks (rules i.file) e=[m] ∧ before l.event e=true ∧
      (main i.file).input.evidence.status l.event .refund=.supported ∧
      (∃ c, candidate z.answer.principal m.source .refund=.ok c) ∧
      ∃ p, authorize z.answer.principal (main i.file).input.evidence (rules i.file) e=.ok p := by
  obtain ⟨s,⟨e,j,t⟩,_⟩ := h.sources.2.2.2.2.2.2 _ mem
  obtain ⟨l,a,id⟩ := (listed_iff ..).mp s
  have look := sameLine a (h.sources.2.2.2.2.1 _ a)
  rw [id] at look
  obtain ⟨path,f,k,mark,p,ok⟩ := h.assigned _ mem
  have g : m ∈ marks (rules i.file) f := by rw [rules,mark]; exact .head _
  have key : m.payment=f.id := (beq_iff_eq ..).mp (List.mem_filter.mp g).2
  have u : f ∈ (returns (main i.file).input).filter (fun x => x.id==e.id) :=
    List.mem_filter.mpr ⟨k,(beq_iff_eq ..).mpr (key.symm.trans t.1.symm)⟩
  rw [t.2.2.2.2.2.2] at u
  have eq : f=e := by simpa using u
  subst f
  obtain ⟨m',l',c,_,_,_,_,_,n,_,src,early,_,cl,st,_⟩ := DerivedReturn.details ok
  have mm := (List.cons.inj (n.symm.trans mark)).1
  subst m'
  have ll := Option.some.inj (src.symm.trans look)
  subst l'
  rw [path] at st cl
  exact ⟨path,by rw [key];exact mark,l,e,a,id,j,t,k,mark,early,st,⟨c,cl⟩,p,ok⟩

theorem uniquePurpose (h : Valid i z v) {m n : Model.Recourse}
    (a : m ∈ priorMarks i.file) (b : n ∈ priorMarks i.file) (same : m.payment=n.payment) :
    m=n := by
  have k := (details h a).2.1
  rw [same,(details h b).2.1] at k
  exact (List.cons.inj k).1.symm

theorem noReuse (h : Valid i z v) {m : Model.Recourse} (a : m ∈ priorMarks i.file) :
    (∀ r ∈ i.file.prior.payouts, r.id≠m.payment ∧ r.source≠m.source) ∧
    (∀ r ∈ i.file.book.rows, r.wire.id≠m.payment ∧ r.wire.source≠m.source) ∧
    (∀ x ∈ (v.result i.file).items, x.event.source≠m.source) ∧ back i.file m.source=0 := by
  obtain ⟨s,_,r,b⟩ := h.sources.2.2.2.2.2.2 _ a
  obtain ⟨l,p,q⟩ := (listed_iff ..).mp s
  obtain ⟨_,_,_,_,_,items,_,rs,bs⟩ := h.sources.2.2.2.2.1 _ p
  rw [q] at items rs bs
  refine ⟨fun x j => ⟨r _ j,rs _ j⟩,fun x j => ⟨b _ j,bs _ j⟩,?_,?_⟩
  · intro x j
    cases v with
    | ordinary w =>
      obtain ⟨y,k,rfl⟩ := List.mem_map.mp j
      exact items y k
    | paired u =>
      obtain ⟨y,k,rfl⟩ := List.mem_map.mp j
      rw [(PaperTotal.unchangedMoney i.file u y).1]; exact items _ k
  · unfold back
    generalize i.file.prior.payouts=xs at rs ⊢
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have e := rs x (.head _)
      have t := ih (fun y j => rs y (.tail _ j))
      simpa [total,ReimbursementCost.countBy,e] using t



def sumAt (d : Dossier) (j : EventId) (es : List Life.Event) :=
  DerivedReturn.received (es.filter (DerivedReturn.linked (rules d) j .refund))

theorem stepAt (d j) (e : Life.Event) (es : List Life.Event) :
    sumAt d j (e::es) = (if DerivedReturn.linked (rules d) j .refund e then
      DerivedReturn.amount e else 0) + sumAt d j es := by
  unfold sumAt
  rw [List.filter_cons]
  split <;> simp [DerivedReturn.received]

theorem sum_append (d j xs ys) :
    sumAt d j (xs++ys)=sumAt d j xs+sumAt d j ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => rw [List.cons_append,stepAt,ih,stepAt,Nat.add_assoc]



theorem transaction (h : Valid i z v) {m : Model.Recourse} (a : m ∈ priorMarks i.file)
    {e : Life.Event} (id : e.id=m.payment) (pre : List Life.Event) (j : EventId) :
    sumAt i.file j (pre++[e]) = sumAt i.file j pre +
      if m.source=j then DerivedReturn.amount e else 0 := by
  obtain ⟨p,k,_⟩ := details h a
  have eq : marks (rules i.file) e=[m] := by rw [marks,id,k]
  rw [sum_append,stepAt]
  simp [DerivedReturn.linked,eq,p,show sumAt i.file j []=0 from rfl]

theorem atEveryCut (h : Valid i z v) (j : EventId) {pre post : List Life.Event}
    (cut : returns (main i.file).input=pre++post) :
    sumAt i.file j pre + sumAt i.file j post + (balance i.file z j).remaining =
      capacity z.answer.principal j ∧ sumAt i.file j pre ≤ capacity z.answer.principal j := by
  have g : sumAt i.file j (returns (main i.file).input) + (balance i.file z j).remaining =
      capacity z.answer.principal j := identity h j
  rw [cut,sum_append] at g
  exact ⟨g,Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq g))⟩

theorem boundAtPayment (h : Valid i z v) {m : Model.Recourse} (a : m ∈ priorMarks i.file)
    {e : Life.Event} (id : e.id=m.payment) {pre post : List Life.Event}
    (cut : returns (main i.file).input=pre++e::post) :
    sumAt i.file m.source pre + DerivedReturn.amount e ≤ capacity z.answer.principal m.source ∧
    ∀ j, j≠m.source → sumAt i.file j (pre++[e])=sumAt i.file j pre := by
  have sep : returns (main i.file).input=(pre++[e])++post := by simp [List.append_assoc,cut]
  have le := (atEveryCut h m.source sep).2
  rw [transaction h a id,if_pos rfl] at le
  exact ⟨le,fun j ne => by rw [transaction h a id,if_neg (Ne.symm ne),Nat.add_zero]⟩



theorem everyOwn (h : Valid i z v) {e : Life.Event} (j : e ∈ i.file.events)
    (way : toDebtor i.file e=true) :
    ∃ m ∈ priorMarks i.file, e.id=m.payment ∧ Stamped i.file m e ∧
      (∀ n ∈ priorMarks i.file, n.payment=e.id → n=m) ∧
      ∀ pre post, returns (main i.file).input=pre++e::post →
        sumAt i.file m.source pre + DerivedReturn.amount e ≤ capacity z.answer.principal m.source ∧
        ∀ k, k≠m.source → sumAt i.file k (pre++[e])=sumAt i.file k pre := by
  obtain ⟨m,t,p⟩ := h.sources.2.2.2.2.2.1 e j way
  obtain ⟨_,⟨f,l,k⟩,_⟩ := h.sources.2.2.2.2.2.2 m t
  have q : f=e := ReimbursementCost.unique_of_key h.basics.1.2.2.2.2.2.1
    (List.mem_append_of_mem_left _ l) (List.mem_append_of_mem_left _ j) (k.1.trans p)
  subst f
  exact ⟨m,t,p.symm,k,fun _ u r => uniquePurpose h u t (r.trans p.symm),
    fun _ _ c => boundAtPayment h t p.symm c⟩



theorem everyDerived (h : Valid i z v) {pre tail : List Cash} {r : Cash}
    (cut : i.file.prior.payouts=pre++r::tail) :
    (journal i.file).filter (fun e => e.id==r.id)=[r.event] ∧
    i.file.prior.payouts.filter (fun p => p.id==r.id)=[r] ∧
    (∀ m ∈ priorMarks i.file, r.id≠m.payment ∧ r.source≠m.source) ∧
    (i.mode=.settled → PaperTotal.Closed i.file r) ∧
    (RowLaw i.file i.notes v.base pre r ∨
      ∃ x, v=.paired x ∧ r.source=x.award.source ∧
        PaperTotal.Target i.file i.notes x.base x.entry x.award pre r) := by
  have j : r ∈ i.file.prior.payouts := by rw [cut]; exact List.mem_append_of_mem_right _ (.head _)
  obtain ⟨a,b⟩ := h.basics.2.2.2.2.2.2.1 r j
  refine ⟨a,b,fun _ k => (noReuse h k).1 _ j,fun eq =>
    h.references.2.1 (by rw [eq]; rfl) r j,?_⟩
  cases v with
  | ordinary w => exact Or.inl (h.entire.2.2.1 _ _ _ cut)
  | paired x =>
    obtain ⟨_,_,_,_,_,f⟩ := h.entire
    have t := f.2.2.2.2.2 _ _ _ cut
    unfold PaperTotal.RowOK at t
    split at t
    · exact Or.inr ⟨x,rfl,by assumption,t⟩
    · exact Or.inl t.1



def VectorLaw (d : Dossier) : List Entry → List Balance → Prop
  | [], [] => True
  | l::ls, b::bs =>
    b.source=l.event.id ∧ b.surplus=l.amount-l.prior ∧
    b.refunded=sumAt d l.event.id (returns (main d).input) ∧
    b.refunded+b.remaining=b.surplus ∧ VectorLaw d ls bs
  | _, _ => False

theorem vector_iff (h : Valid i z v) (bs : List Balance) :
    (display i.file z v).own=bs ↔ VectorLaw i.file (lots i.file z) bs := by
  change ((lots i.file z).map fun l => l.event.id).map (balance i.file z)=bs ↔ _
  have u : ∀ l ∈ lots i.file z, Source i.file z l := by
    intro l m; exact (lots_iff ..).mp m
  generalize lots i.file z=xs at u ⊢
  induction xs generalizing bs with
  | nil => cases bs <;> simp [VectorLaw]
  | cons l ls ih =>
    have q := u l (.head _)
    have next := fun ys => ih ys (fun x j => u x (.tail _ j))
    cases bs with
    | nil => simp [VectorLaw]
    | cons b bs =>
      obtain ⟨_,_,_,eq,c,_⟩ := h.sources.2.2.2.2.1 _ q
      have cap : l.amount-l.prior=capacity z.answer.principal l.event.id := by rw [←eq]; exact c
      simp only [List.map_cons,List.cons.injEq,VectorLaw,next,cap]
      constructor
      · rintro ⟨rfl,k⟩; exact ⟨rfl,rfl,rfl,identity h _,k⟩
      · obtain ⟨id,n,p,r⟩ := b
        rintro ⟨rfl,rfl,rfl,e,k⟩
        have eq := Nat.add_left_cancel ((identity h l.event.id).trans e.symm)
        change Separate.remainder (main i.file) z l.event.id=r at eq
        exact ⟨by rw [←eq];rfl,k⟩



def Right (d : Dossier) (v : Variant) (x : Item) (a k n r : Nat) : Prop :=
  match v with
  | .ordinary _ => ReturnToDebtor.claim x d.question.plan.trigger a k n r
  | .paired t =>
    if x.event.source=t.award.source then
      PaperTotal.RightAt (PaperTotal.finish d t) d.question.plan
        (right d t.base t.entry) t.award a k n r
    else ReturnToDebtor.claim x d.question.plan.trigger a k n r

private theorem onPosting (h : Valid i z v) {y : Item}
    (m : y ∈ (table i.file v.base).items) (lim : Limit i.file y) (a c n r : Nat) :
    (post i.file y).event.decision=.due a c n r ↔
      ReturnToDebtor.claim (post i.file y) i.file.question.plan.trigger a c n r := by
  obtain ⟨ts,g,j⟩ := (Inbox.graph (main i.file) i.file.packet i.file.question
    v.base.duty (table i.file v.base)).mpr ⟨z,_,_,_,h.opening,rfl⟩
  rw [adjust _ _ (costs h m).2.1,←Inbox.debtor_iff g j m]
  rcases lim with e | ⟨_,_,_,_,e,le⟩
  · cases q : y.event.decision <;> simp [post,q,e]
  · simp only [post,e,Outcome.due.injEq,Nat.sub_eq_iff_eq_add' le]

theorem due_iff (h : Valid i z v) {x : Item} (m : x ∈ (v.result i.file).items) (a c n r : Nat) :
    x.event.decision=.due a c n r ↔ Right i.file v x a c n r := by
  cases v with
  | ordinary w =>
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
    exact onPosting h j (h.entire.2.2.2 y j) a c n r
  | paired t =>
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,_,_,_,_,f⟩ := h.entire
    rw [Right,(PaperTotal.unchangedMoney ..).1]
    by_cases q : y.event.source=t.award.source
    · simp only [if_pos q,PaperTotal.revise]; exact PaperTotal.due_iff ..
    · simp only [if_neg q,PaperTotal.revise]
      exact onPosting h j ((f.2.2.2.2.1 y j).resolve_left q) a c n r



theorem joint_iff (i : Request) (bs : List Balance) (j a k n r : Nat) :
    (∃ y ∈ (inspect i).conditional, y.own=bs ∧
      ∃ x ∈ y.entries, x.source=j ∧ x.decision=.due a k n r) ↔
    ∃ z v, Valid i z v ∧ VectorLaw i.file (lots i.file z) bs ∧
      ∃ x ∈ (v.result i.file).items, x.event.source=j ∧ Right i.file v x a k n r := by
  constructor
  · rintro ⟨y,g,e,b,kb,s,u⟩
    obtain ⟨z,v,h,rfl⟩ := (conditional_iff ..).mp g
    obtain ⟨x,j,rfl⟩ := List.mem_map.mp kb
    exact ⟨z,v,h,(vector_iff h bs).mp e,x,j,s,(due_iff h j ..).mp u⟩
  · rintro ⟨z,v,h,e,x,j,s,u⟩
    exact ⟨_,(conditional_iff ..).mpr ⟨z,v,h,rfl⟩,(vector_iff h bs).mpr e,
      account i.file x,List.mem_map.mpr ⟨x,j,rfl⟩,s,(due_iff h j ..).mpr u⟩




theorem beforeRegister (h : Valid i z v) {e : Life.Event} (mem : e ∈ i.file.events)
    {p : ReimbursementCost.Payment} (row : p ∈ i.file.book.rows) :
    before e p.actual=true := by
  let f := fun a : Life.Event => (⟨a.id,a.debt,atEvent a,a.fact⟩ : Dogma.Item Fact)
  have ordered : Trace.Admissible ((i.file.events++i.file.book.rows.map
      ReimbursementCost.Payment.actual).map f) := h.basics.1.2.2.2.2.2.2.1
  rw [List.map_append] at ordered
  have earlier {xs ys : List (Dogma.Item Fact)} (t : Trace.Admissible (xs++ys))
      {x y} (m : x ∈ xs) (j : y ∈ ys) : x.time.earlier y.time=true := by
    induction xs with
    | nil => contradiction
    | cons a xs ih =>
      cases t with
      | cons _ _ tail ok =>
        rcases List.mem_cons.mp m with rfl|k
        · exact (Moment.before_iff ..).mpr (ok _ (List.mem_append_of_mem_right _ j)).2
        · exact ih tail k
  exact earlier ordered (List.mem_map_of_mem _ mem)
    (List.mem_map_of_mem _ (List.mem_map_of_mem _ row))


theorem strictJoint_iff (i : Request) (bs : List Balance) (j a k n r : Nat) :
    (∃ y ∈ (inspect i).strictAnswers, y.own=bs ∧
      ∃ x ∈ y.entries, x.source=j ∧ x.decision=.due a k n r) ↔
    (∃ t, Integrated.Recorded (actual i.file) t ∧ t.passes strict=true) ∧
    ∃ z v, Valid i z v ∧ VectorLaw i.file (lots i.file z) bs ∧
      ∃ x ∈ (v.result i.file).items, x.event.source=j ∧ Right i.file v x a k n r := by
  rw [←joint_iff]
  simp only [strict_iff,conditional_iff]
  constructor
  · rintro ⟨y,⟨s,g⟩,u⟩; exact ⟨s,y,g,u⟩
  · rintro ⟨s,y,g,u⟩; exact ⟨y,⟨s,g⟩,u⟩


theorem cap (h : Valid i z v) {x : Item} (m : x ∈ (v.result i.file).items)
    {a k n r} (g : Right i.file v x a k n r) :
    back i.file x.event.source+r=n ∧ n≤x.expense ∧
    a=i.file.terms.original ∧ k=i.file.terms.creditor := by
  have basic {y : Item} (p : y ∈ (table i.file v.base).items)
      (b : ReturnToDebtor.claim (post i.file y) i.file.question.plan.trigger a k n r) :
      back i.file y.event.source+r=n ∧ n≤y.expense ∧
      a=i.file.terms.original ∧ k=i.file.terms.creditor := by
    obtain ⟨eq,l,_,d,c⟩ := Inbox.Only.cap _ _ _ _ _ _ b
    obtain ⟨⟨_,_,db,cr,_⟩,_⟩ := costs h p
    exact ⟨eq,l,d.trans db,c.trans cr⟩
  cases v with
  | ordinary w =>
    obtain ⟨y,p,rfl⟩ := List.mem_map.mp m
    exact basic (y:=y) p g
  | paired t =>
    obtain ⟨y,p,rfl⟩ := List.mem_map.mp m
    obtain ⟨b,_,focus,ck,sz,_⟩ := h.entire
    have lim := PaperTotal.bounds ((PaperTotal.diagnose_iff ..).mpr ⟨ck,sz⟩)
    have eq := PaperTotal.unchangedMoney i.file t y
    simp only [Right,eq.1] at g
    rw [eq.1,eq.2.2.2.2.2.2.1]
    split at g
    · next key =>
      have j : t.entry ∈ PaperTotal.focus t.base b.source := by rw [focus];exact .head _
      let u := ReturnToDebtor.view i.file.packet i.file.question t.base.hearing t.entry
      have mu : u ∈ (table i.file t.base).items :=
        List.mem_map.mpr ⟨_,(List.mem_filter.mp j).1,rfl⟩
      have eqy : y=u := by
        have uq := (Inbox.Only.only_iff ..).mpr (costs h mu).1.1
        have he : y.event.source=u.event.source := key.trans lim.1
        have k' : y ∈ (table i.file t.base).items.filter (fun e => e.event.source==u.event.source) :=
          List.mem_filter.mpr ⟨p,(beq_iff_eq ..).mpr he⟩
        change (table i.file t.base).items.filter (fun e => e.event.source==u.event.source)=[u] at uq
        rw [uq] at k'
        simpa using k'
      obtain ⟨⟨_,_,db,cr,_⟩,_⟩ := costs h mu
      have l := (PaperTotal.threshold g lim.2.2.1).1
      rw [key,eqy]
      exact ⟨g.2.2.2.2,l,g.2.2.1.trans db,g.2.2.2.1.trans cr⟩
    · next diff =>
      simp only [PaperTotal.revise,if_neg diff] at g
      exact basic (y:=y) p g



theorem noPooling (h : Valid i z v) {rule : Inbox.Only.Rule}
    {ps : List Inbox.Only.Part} (ok : Inbox.Only.together rule (v.result i.file) ps=true)
    {p : Inbox.Only.Part} (m : p ∈ ps) :
    p.what=.restitution ∧ ∃ x ∈ (v.result i.file).items, x.event.source=p.origin ∧
      back i.file p.origin + Inbox.Only.total p.origin ps ≤ x.expense ∧ p.origin ∉ ids i.file z := by
  obtain ⟨_,_,t⟩ := (Inbox.Only.marked ..).mp (List.all_eq_true.mp ((Bool.and_eq_true ..).mp ok).2 p m)
  obtain ⟨x,a,c,n,r,k,f,_,_,out,_,eq⟩ := (Inbox.Only.permit ..).mp t
  obtain ⟨j,id⟩ := Inbox.Only.member k
  have s : x.event.source=p.origin := id
  obtain ⟨bal,le,_⟩ := cap h j ((due_iff h j ..).mp out)
  rw [s,←eq,←Nat.add_assoc] at bal
  refine ⟨f,x,j,s,Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq bal) le),?_⟩
  intro u
  obtain ⟨l,ml,key⟩ := (listed_iff ..).mp u
  have apart := (h.sources.2.2.2.2.1 _ ml).2.2.2.2.2.1
  cases v with
  | ordinary w =>
    obtain ⟨y,j',rfl⟩ := List.mem_map.mp j
    exact apart y j' (s.trans key.symm)
  | paired t =>
    obtain ⟨y,j',rfl⟩ := List.mem_map.mp j
    rw [(PaperTotal.unchangedMoney ..).1] at s
    exact apart y j' (s.trans key.symm)

end Dogma.Repeat.ReturnBeforeExpense.SurplusMap
