import Dogma.AncillaryExpenseReview
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

namespace Dogma.AncillaryExpense
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Repeat.Immediate.SeriesLink.Inbox
open Bases (Frame Cell)
open Bundle (Rated)


variable {v : Bases.Reading} {i : Integrated.Request} {s : Packet} {q : Question}
  {f : Frame} {e : Edge} {ys : List Rated} {w : Repeat.Facts}
  {u : Bases.Finding} {x y : Cell}



theorem extension_iff (ready : Bases.Ready v i s q f) (edge : Located i f q e)
    (complete : full s = true) (plan : Bases.SecondLook.Coherent i f.book)
    (mail : Admissible s ys) (core : Core v i f s q e ys u) :
    (∃ a, Published v i s q f e ys a u) ↔
      ∃ a, Extends (evidenceAt f q e (digest s.asOf ys)) a ∧ Follows e a u.course := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨_,_,_,_,_,k,j,_⟩ := (criterion ..).mp h
    exact ⟨a,k,j⟩
  · rintro ⟨a,k,j⟩
    exact ⟨a,(criterion ..).mpr ⟨ready,edge,complete,plan,mail,k,j,core⟩⟩



theorem sharedBoundary {cs : List Pair.Cost} {c : Pair.Cost} {l : Ledger.Line}
    {k : Surety.Contract} (a : Bases.Ready v i s q f) (list : q.costs = cs ++ [c])
    (row : f.book.answer.principal.book.lookup c.source = some l)
    (con : f.book.answer.principal.security.contract = some k)
    (room : total charge (prior f.book.answer.principal l.event) < k.limit) :
    (review v i s q).results = [] := by
  cases t : (review v i s q).results with
  | nil => rfl
  | cons x xs =>
    obtain ⟨ys,w,u⟩ := x
    have m : Version.mk ys w u ∈ (review v i s q).results := by rw [t]; exact .head _
    obtain ⟨b,d,p⟩ := (results_iff ..).mp m
    obtain ⟨r,h,_⟩ := (criterion ..).mp p
    have eq := Option.some.inj (((Bases.frame_iff ..).mpr a).symm.trans ((Bases.frame_iff ..).mpr r))
    subst b
    obtain ⟨_,eq,look,cover,_,_,_,_,_,_,paid,_⟩ := h
    have last : c = d.last := by
      have rev := congrArg List.reverse (list.symm.trans eq)
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.cons_append,List.cons.injEq] at rev
      exact rev.1
    rw [last,look] at row
    rw [con] at cover
    rw [←Option.some.inj row,Option.some.inj cover,paid] at room
    exact False.elim (Nat.lt_irrefl _ room)

theorem source (h : Published v i s q f e ys w u) (m : x ∈ u.course) :
    ∃ c ∈ e.core, Pair.From f.book (Series.info (form q (digest s.asOf ys)) c) x.history := by
  obtain ⟨_,_,_,_,_,_,_,a,_⟩ := (criterion ..).mp h
  exact (Series.everyKey _ _ _ _ a).2 _ (List.mem_map.mpr ⟨_,m,rfl⟩)

theorem valid (h : Published v i s q f e ys w u) (m : x ∈ u.course) :
    Bases.Valid v s q (digest s.asOf ys) x := by
  obtain ⟨_,_,_,_,_,_,_,_,j,_⟩ := (criterion ..).mp h
  exact Bases.localValid _ _ _ _ _ j x m

theorem coverage (h : Published v i s q f e ys w u) :
    inventory f = Series.keys (u.course.map Cell.history) ++ [e.last.source] ∧
    FilingReview.basis f.book.answer.principal e.last.source =
      .ineligible e.row.event .outsideScope ∧
    (∀ a ∈ u.course, a.history.e.claim.source ≠ e.last.source ∧
      FilingReview.basis f.book.answer.principal a.history.e.claim.source =
        .eligible a.history.e.second a.history.e.claim) ∧
    Untied i f.book e.last.source := by
  obtain ⟨_,b,_,_,_,_,_,atc,_⟩ := (criterion ..).mp h
  have gap := outside b
  obtain ⟨ids,ls,_,_,_,_,_,_,_,_,_,_,links⟩ := b
  refine ⟨?_,gap,?_,links⟩
  · rw [←ids,ls,List.map_append,(Series.everyKey _ _ _ _ atc).1];rfl
  intro a ma
  obtain ⟨_,_,p⟩ := source h ma
  have pos := Bases.byID p
  refine ⟨?_,pos⟩
  intro same
  rw [same,gap] at pos
  contradiction

theorem probed (h : Published v i s q f e ys w u) :
    (review v i s q).probe e.last.source = some (.ineligible e.row.event .outsideScope,.outside) ∧
    ∀ a ∈ u.course, (review v i s q).probe a.history.e.claim.source =
      some (.eligible a.history.e.second a.history.e.claim,.core) := by
  obtain ⟨ids,gap,core,_⟩ := coverage h
  obtain ⟨xs,t,m⟩ := h
  cases xs with
  | nil => contradiction
  | cons hd tl =>
    have inc : e.last.source ∈ inventory f := by
      rw [ids]; exact List.mem_append_of_mem_right _ (.head _)
    constructor
    · simp [Report.probe,t,inc,gap]
    intro a ma
    obtain ⟨ne,act⟩ := core a ma
    have member : a.history.e.claim.source ∈ inventory f := by
      rw [ids]
      exact List.mem_append_of_mem_left _ (List.mem_map.mpr ⟨a.history,
        List.mem_map.mpr ⟨a,ma,rfl⟩,rfl⟩)
    simp [Report.probe,t,member,ne,act]

private theorem failureAtEnd {z g cs hs c}
    (a : Series.Attached z g cs hs) (fail : extract z (Series.info g c) = .error .notRepeat) :
    Series.trace z g (cs ++ [c]) = .error (.unreadable c.source .notRepeat) := by
  induction a with
  | nil => simp [Series.trace,fail]
  | @cons head tail _ _ one _ ih =>
    change Series.trace z g (head :: (tail ++ [c])) = _
    rw [Series.trace,one.1]
    dsimp only
    rw [ih]
    rfl


theorem oldFailure (h : Published v i s q f e ys w u) :
    Bases.Separate.lines v i f s q ys = .error (.unreadable e.last.source .notRepeat) := by
  obtain ⟨a,b,_,_,_,_,_,front,_⟩ := (criterion ..).mp h
  have dutyOK := (duty_iff ..).mpr a.2.2.1
  have missing : extract f.book (Series.info (form q (digest s.asOf ys)) e.last) =
      .error .notRepeat := by
    simp [extract,Series.info,form,dutyOK,outside b,bind,Except.bind,throw]
    rfl
  have fail := failureAtEnd front missing
  have ids : (form q (digest s.asOf ys)).costs.map Pair.Cost.source =
      Series.sources f.book f.instruction.duty := b.1
  have ls : (form q (digest s.asOf ys)).costs = e.core ++ [e.last] := b.2.1
  have ne : Series.sources f.book f.instruction.duty ≠ [] := by
    rw [←ids,ls,List.map_append]
    simp
  have dis : duty f.book (form q (digest s.asOf ys)).discharge =
      some f.instruction.duty := dutyOK
  unfold Bases.Separate.lines Bases.enumerate Series.inspect
  rw [dis]
  dsimp only
  rw [if_neg ne,if_pos ids,ls,fail]
  rfl



theorem sameLetters (h : Published v i s q f e ys w u) :
    Bundle.OfLetters s.asOf (atEvent e.row.event) ys w ∧
    ∀ a ∈ u.course, Bundle.OfLetters s.asOf (atEvent a.history.e.second) ys a.facts := by
  obtain ⟨_,_,_,_,g,t,_⟩ := (criterion ..).mp h
  have both (d : Duty) (j : Pair.Cost) (b : Event) (r : Repeat.Facts)
      (k : Extends (originalFile f.book (Series.info (form q (digest s.asOf ys)) j) d b) r) :
      Bundle.OfLetters s.asOf (atEvent b) ys r := by
    obtain ⟨z,p,v',y,_⟩ := k
    have sent := supportedFacts s ys .dispatch g (instant d.paid)
      (atEvent b) r.sent r.timelySend z p
    have got := supportedFacts s ys .delivery g (instant d.paid)
      (atEvent b) r.delivered r.timelyDelivery ((Evidence.meet_iff ..).mp v').1 y
    exact ⟨sent.1,got.1,sent.2,got.2⟩
  refine ⟨both f.instruction.duty e.last _ _ ((Positions.possible ..).mp t).1,?_⟩
  intro a m
  obtain ⟨j,_,r⟩ := source h m
  exact both a.history.e.obligation j _ _
    ((Positions.actual _ _ _ r.1 _).mp (valid h m).2.1).1

theorem onePlan (h : Published v i s q f e ys w u) :
    (∃ π, PlanCheck.Compatible f.book.answer π ∧ PlanCheck.Across i.input f.book.answer π) ∧
    Bases.Joint v s q (digest s.asOf ys) u.course ∧
    (q.unit = .together → ∀ a ∈ u.course, ∀ b ∈ u.course, ∀ p r,
      a.history.pick q.plan.election = some p → b.history.pick q.plan.election = some r → p = r) ∧
    Series.nowPaid (u.course.map Bases.previousRow) ≤ e.contract.limit ∧
    ∀ a ∈ u.course, a.history.actual.paid ≤ a.history.e.claim.limit ∧
      (a.history.cash.fromCreditor = 0 ∨ a.history.cash.fromDebtor = 0) := by
  obtain ⟨_,_,_,co,_,_,_,_,j,eq,_⟩ := (criterion ..).mp h
  exact ⟨co,j,fun t _ ma _ mb _ _ => Bases.oneChoice j t ma mb,
    eq ▸ Bases.budget j,fun _ m => Bases.once (valid h m)⟩

theorem receiptLock (h : Published v i s q f e ys w u) (a : x ∈ u.course)
    (b : y ∈ u.course) {m n : Model.Recourse}
    (k : m ∈ x.history.actual.payments) (l : n ∈ y.history.actual.payments) :
    x.history.pick q.plan.election = some m.path ∧
    y.history.pick q.plan.election = some n.path ∧
    (m.payment = n.payment → m = n ∧ x = y) ∧ (q.unit = .together → m.path = n.path) := by
  obtain ⟨r,_,_,_,_,_,_,_,j,_⟩ := (criterion ..).mp h
  obtain ⟨_,_,sx⟩ := source h a
  obtain ⟨_,_,sy⟩ := source h b
  obtain ⟨p,z,one⟩ := Bases.actual r.2.1 sx m k
  obtain ⟨t,o,two⟩ := Bases.actual r.2.1 sy n l
  have first := bindingPayment _ q.plan.election _ z k
  have second := bindingPayment _ q.plan.election _ o l
  refine ⟨first,second,?_,fun together => Bases.oneChoice j together a b first second⟩
  intro eq
  rw [eq,two] at one
  have id := (List.cons.inj one).1.symm
  have mark := Bases.byID sx
  rw [←p,id,t,Bases.byID sy] at mark
  have same := (FilingReview.Basis.eligible.inj mark).1
  refine ⟨id,?_⟩
  rcases Bases.relative _ _ _ _ _ j _ _ a b with yes|lt|lt
  · exact yes
  · have v' : before x.history.e.second y.history.e.second = true := lt.1
    simp [same,before] at v'
  · have v' : before y.history.e.second x.history.e.second = true := lt.1
    simp [same,before] at v'

theorem receipts (h : Published v i s q f e ys w u) (m : x ∈ u.course) :
    let j := x.history.e.claim.source
    let rs := FilingReview.fromSource j (FilingReview.payments i.input)
    x.history.cash.fromDebtor = FilingReview.totalPaid (FilingReview.regressOnly rs) ∧
    x.history.cash.fromCreditor =
      FilingReview.totalPaid (rs.filter fun a => a.mark.path == .refund) ∧
    x.history.cash.fromCreditor + x.history.cash.fromDebtor = x.history.actual.paid ∧
    (∀ d, d ∈ (Bases.SecondLook.writings f.book j).map Integrated.Entry.document ↔
       d ∈ i.visibleDocs ∧ d.filing.source = j) ∧
    (∀ a ∈ Bases.SecondLook.writings f.book j, Bases.SecondLook.ValidForm f.book j a) := by
  have r := ((criterion ..).mp h).1
  have base := Bases.SecondLook.primary r
  have money : f.book.money = FilingReview.payments i.input := by
    have ob := r.2.1
    cases p : f.stamp with
    | certified => rw [p] at ob; exact ob.1.money
    | conditional =>
      rw [p] at ob
      obtain ⟨_,_,_,_,_,_,z,_⟩ := ob
      rw [z];rfl
  have sum : x.history.cash.fromCreditor + x.history.cash.fromDebtor = x.history.actual.paid := by
    have k := (valid h m).2.2.2
    have paid : x.history.permitted q.plan.election
        (Bases.useRights s q (digest s.asOf ys) x) = true := by
      unfold Bases.Agrees at k
      split at k
      · exact k.1
      · have act := k.2
        unfold Common.assess at act
        split at act
        · assumption
        contradiction
    exact (beq_iff_eq ..).mp ((Bool.and_eq_true ..).mp paid).1
  dsimp only
  refine ⟨?_,?_,sum,Bases.SecondLook.complete base _,fun _ p => Bases.SecondLook.formOf base p⟩
  all_goals
    obtain ⟨_,_,g⟩ := source h m
    rw [←money,(Pair.matchSource _ _ _ g).2.2.1,g.2]
    rfl

theorem direction (h : Published v i s q f e ys w u) (m : x ∈ u.course) :
    x.history.e.claim.holder = f.instruction.duty.surety ∧
    x.history.e.claim.debtor = f.instruction.duty.debtor ∧
    x.history.file.creditor = f.book.answer.principal.h.terms.creditor ∧
    x.history.e.claim.source = x.history.e.second.id ∧
    x.history.e.claim.limit =
      f.book.answer.principal.book.cost x.history.e.claim.source .excess ∧
    0 < x.history.e.claim.limit := by
  have ready := ((criterion ..).mp h).1
  have st := Bases.SecondLook.established (Bases.SecondLook.primary ready)
  obtain ⟨_,_,g⟩ := source h m
  obtain ⟨d,src,key,holder,debtor,_⟩ := Pair.matchSource _ _ _ g
  have dt := Option.some.inj (d.symm.trans ((duty_iff ..).mpr ready.2.2.1))
  obtain ⟨_,_,_,can⟩ := FilingReview.basis_iff.mp (Bases.byID g)
  obtain ⟨row,hit,_,ok⟩ := FilingReview.candidate_iff_ledger.mp can
  obtain ⟨eq,p⟩ := FilingReview.limit hit ok
  rw [dt] at holder debtor
  exact ⟨holder,debtor,by rw [g.2];rfl,key.trans src.symm,
    eq.trans (E.exactCost st.sound.once hit .excess).symm,p⟩



def Allowed (v : Bases.Reading) (s : Packet) (q : Question)
    (ys : List Rated) (x : Cell) (p : Path) :=
  (∀ t, x.history.pick q.plan.election = some t → t = p) ∧
  ((p = .refund ∧ x.facts.noRetention = true ∧
       (q.basis ≠ .both ∨ Breach s ys q.plan.notice.trigger)) ∨
   (p = .repeatRegress ∧ (v = .separate ∨ x.facts.noRetention = true) ∧
       Grounds.Independent q.plan.notice x.facts ∧
       (q.basis = .atExpense ∨ Breach s ys q.plan.notice.trigger)))

theorem local_iff (h : Published v i s q f e ys w u) (m : x ∈ u.course) (p : Path) :
    Bases.Can s q (digest s.asOf ys) x p ↔ Allowed v s q ys x p := by
  obtain ⟨_,_,_,_,g,_⟩ := (criterion ..).mp h
  obtain ⟨a,b⟩ := Bases.criteria g (valid h m)
  simp only [Bases.Can,Allowed,a,b,and_assoc]

theorem common_iff (h : Published v i s q f e ys w u) (p : Path) :
    p ∈ u.common ↔ ∀ a ∈ u.course, Allowed v s q ys a p := by
  obtain ⟨_,edge,_,_,_,_,_,atc,_,_,_,eq⟩ := (criterion ..).mp h
  have ne : u.course ≠ [] := by
    intro empty
    rw [empty,List.map_nil] at atc
    have pos := edge.2.2.2.2.1
    have k := (Series.everyKey _ _ _ _ atc).1
    cases z : e.core with
    | nil => exact pos z
    | cons => simp [z,Series.keys] at k
  rw [eq,Bases.ways_iff]
  exact ⟨fun k a m => (local_iff h m p).mp (k.2 a m),
    fun k => ⟨ne,fun a m => (local_iff h m p).mpr (k a m)⟩⟩



def paths (s : Packet) (q : Question) (a : Version) (x : Cell) :=
  if q.unit = .together then a.finding.common
  else Bases.ways s q (digest s.asOf a.mail) [x]

def toClaim (x : Cell) (p : Path) : Ledger.Claim :=
  let c := x.history.e.claim
  ⟨c.source,p,c.holder,if p = .refund then x.history.file.creditor else c.debtor,
    c.limit,x.history.actual.paid⟩

def claims (s : Packet) (q : Question) (a : Version) :=
  a.finding.course.bind fun x =>
    if x.history.actual.paid < x.history.e.claim.limit then
      (paths s q a x).map (toClaim x)
    else []

def Report.demands (r : Report) :=
  r.results.map fun a => (a,claims r.packet r.question a)

theorem paths_iff (h : Published v i s q f e ys w u) (m : x ∈ u.course) (p : Path) :
    p ∈ paths s q ⟨ys,w,u⟩ x ↔
      Allowed v s q ys x p ∧ (q.unit = .together → ∀ a ∈ u.course, Allowed v s q ys a p) := by
  by_cases t : q.unit = .together
  · simp only [paths,if_pos t,common_iff h,true_implies]
    exact ⟨fun a => ⟨a x m,fun _ => a⟩,fun k => k.2 t⟩
  · simp [paths,t,Bases.ways_iff,local_iff h m]

theorem claims_iff (h : Published v i s q f e ys w u) (c : Ledger.Claim) :
    c ∈ claims s q ⟨ys,w,u⟩ ↔
    ∃ a ∈ u.course, a.history.actual.paid < a.history.e.claim.limit ∧
      Allowed v s q ys a c.path ∧
      (q.unit = .together → ∀ b ∈ u.course, Allowed v s q ys b c.path) ∧
      c = toClaim a c.path := by
  rw [claims,Dogma.Joint.collect]
  constructor
  · rintro ⟨a,m,k⟩
    split at k
    · rename_i pos
      obtain ⟨p,b,rfl⟩ := List.mem_map.mp k
      obtain ⟨ok,j⟩ := (paths_iff h m _).mp b
      exact ⟨a,m,pos,ok,j,rfl⟩
    · contradiction
  · rintro ⟨a,m,pos,b,g,r⟩
    refine ⟨a,m,?_⟩
    rw [if_pos pos]
    exact List.mem_map.mpr ⟨c.path,(paths_iff h m _).mpr ⟨b,g⟩,r.symm⟩

theorem reverse_iff (h : Published v i s q f e ys w u) (m : x ∈ u.course) (d k n r) :
    x.consequence = .regular (.due d k n r) ↔ x.facts.noRetention = true ∧
      Common.Supported x.history q.plan (Bases.useRights s q (digest s.asOf ys) x) d k n r :=
  Bases.restitution (valid h m) d k n r



def Requested (v i s q ys w u) (c : Ledger.Claim) :=
  ∃ offers, (Version.mk ys w u,offers) ∈ (review v i s q).demands ∧ c ∈ offers

theorem demand_iff (v i s q ys w u c) :
    Requested v i s q ys w u c ↔
    ∃ f e, Bases.Ready v i s q f ∧ Located i f q e ∧ full s = true ∧
      Bases.SecondLook.Coherent i f.book ∧ Admissible s ys ∧
      Extends (evidenceAt f q e (digest s.asOf ys)) w ∧ Follows e w u.course ∧
      Core v i f s q e ys u ∧
      ∃ a ∈ u.course, a.history.actual.paid < a.history.e.claim.limit ∧
        Allowed v s q ys a c.path ∧
        (q.unit = .together → ∀ b ∈ u.course, Allowed v s q ys b c.path) ∧
        c = toClaim a c.path := by
  constructor
  · rintro ⟨offers,t,k⟩
    obtain ⟨a,m,b⟩ := List.mem_map.mp t
    obtain ⟨eq,rfl⟩ := Prod.mk.inj b
    subst a
    obtain ⟨f,e,g⟩ := (results_iff ..).mp m
    obtain ⟨r,l,b,p,j,ext,after,core⟩ := (criterion ..).mp g
    exact ⟨f,e,r,l,b,p,j,ext,after,core,(claims_iff g c).mp k⟩
  · rintro ⟨f,e,r,l,b,p,j,ext,after,core,k⟩
    have g := (criterion ..).mpr ⟨r,l,b,p,j,ext,after,core⟩
    have m := (results_iff ..).mpr ⟨f,e,g⟩
    exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,(claims_iff g _).mpr k⟩



theorem twoPaths_iff (h : Published v i s q f e ys w u) (m : x ∈ u.course)
    (unit : q.unit = .each ∨ u.course = [x])
    (free : x.history.pick q.plan.election = none)
    (missed : Breach s ys q.plan.notice.trigger) :
    (Path.refund ∈ paths s q ⟨ys,w,u⟩ x ∧ Path.repeatRegress ∈ paths s q ⟨ys,w,u⟩ x) ↔
    x.facts.noRetention = true ∧ Grounds.Independent q.plan.notice x.facts := by
  have localOnly (p : Path) :
      p ∈ paths s q ⟨ys,w,u⟩ x ↔ Allowed v s q ys x p := by
    rw [paths_iff h m]
    refine ⟨And.left,fun k => ⟨k,?_⟩⟩
    intro t a mem
    rcases unit with u1|u1
    · simp [t] at u1
    · rw [u1] at mem
      rw [show a = x by simpa using mem]
      exact k
  rw [localOnly,localOnly]
  simp [Allowed,free,missed]
  exact fun k _ => .inr k

theorem claimFacts (h : Published v i s q f e ys w u) {c : Ledger.Claim}
    (k : c ∈ claims s q ⟨ys,w,u⟩) :
    c.source ≠ e.last.source ∧ c.holder = f.instruction.duty.surety ∧
    ((c.path = .refund ∧ c.debtor = f.book.answer.principal.h.terms.creditor) ∨
     (c.path = .repeatRegress ∧ c.debtor = f.instruction.duty.debtor)) ∧
    c.limit = f.book.answer.principal.book.cost c.source .excess ∧
    0 < c.due ∧ c.recovered + c.due = c.limit := by
  obtain ⟨a,m,lt,ok,_,eq⟩ := (claims_iff h c).mp k
  obtain ⟨holder,debtor,creditor,_,cost,_⟩ := direction h m
  have ne := ((coverage h).2.2.1 _ m).1
  have led : c.recovered < c.limit := by rw [eq]; exact lt
  refine ⟨by rw [eq];exact ne,by rw [eq];exact holder,?_,by rw [eq];exact cost,
    Nat.sub_pos_of_lt led,Nat.add_sub_of_le (Nat.le_of_lt led)⟩
  rcases ok.2 with ⟨p,_⟩|⟨p,_⟩
  · left;exact ⟨p,by rw [eq,p];exact creditor⟩
  · right;exact ⟨p,by rw [eq,p];exact debtor⟩




def distinct : List Ledger.Claim → Bool
  | [] => true
  | c :: cs => cs.all (fun d => c.source != d.source) && distinct cs

def Once : List EventId → Prop
  | [] => True
  | a :: xs => a ∉ xs ∧ Once xs

theorem distinct_iff (cs : List Ledger.Claim) :
    distinct cs = true ↔ Once (cs.map Ledger.Claim.source) := by
  induction cs with
  | nil => simp [distinct,Once]
  | cons c cs ih =>
    simp only [distinct,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,ih,List.map_cons,Once,List.mem_map]
    apply and_congr_left
    exact fun _ => ⟨fun h ⟨d,m,k⟩ => h d m k.symm,fun h d m k => h ⟨d,m,k.symm⟩⟩

def checkSet (q : Question) (options cs : List Ledger.Claim) :=
  !cs.isEmpty && distinct cs && cs.all (fun c =>
    decide (c ∈ options) && (q.unit != .together || cs.all (fun d => d.path == c.path)))

def Together (q : Question) (options cs : List Ledger.Claim) :=
  cs ≠ [] ∧ Once (cs.map Ledger.Claim.source) ∧
  (∀ c ∈ cs, c ∈ options) ∧
  (q.unit = .together → ∀ c ∈ cs, ∀ d ∈ cs, d.path = c.path)

theorem set_iff (q options cs) : checkSet q options cs = true ↔ Together q options cs := by
  have ne (ls : List Ledger.Claim) : (!ls.isEmpty) = true ↔ ls ≠ [] := by
    cases ls <;> simp [List.isEmpty]
  simp only [checkSet,Together,Bool.and_eq_true,ne,distinct_iff,List.all_eq_true,
    decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · rintro ⟨⟨a,b⟩,all⟩
    exact ⟨a,b,fun c m => (all c m).1,fun t c m => (all c m).2.resolve_left (not_not_intro t)⟩
  · rintro ⟨a,b,all,same⟩
    refine ⟨⟨a,b⟩,fun c m => ⟨all c m,?_⟩⟩
    by_cases t : q.unit = .together
    · exact Or.inr (same t c m)
    · exact Or.inl t

def Report.assess (r : Report) (cs : List Ledger.Claim) : Option Dogma.Evidence :=
  if r.results.isEmpty then none
  else some (Dogma.Evidence.conclude r.results fun a =>
    checkSet r.question (claims r.packet r.question a) cs)

theorem silent_iff (r : Report) (cs) : r.assess cs = none ↔ r.results = [] := by
  cases h : r.results <;> simp [Report.assess,h,List.isEmpty]

theorem certain_iff (r : Report) (cs) :
    r.assess cs = some .yes ↔ (∃ a, a ∈ r.results) ∧
      ∀ a ∈ r.results, Together r.question (claims r.packet r.question a) cs := by
  unfold Report.assess
  split
  · rename_i h
    cases g : r.results <;> simp [g,List.isEmpty] at h ⊢
  · simp only [Option.some.injEq,Dogma.Evidence.certain_iff,set_iff]

theorem allowed_iff (r : Report) (cs) :
    (∃ b, r.assess cs = some b ∧ b.allows true = true) ↔
    ∃ a ∈ r.results, Together r.question (claims r.packet r.question a) cs := by
  unfold Report.assess
  split
  · rename_i h
    cases g : r.results <;> simp [g,List.isEmpty] at h ⊢
  · simp only [Option.some.injEq,←set_iff,←Dogma.Evidence.conclude_iff]
    exact ⟨fun ⟨_,e,k⟩ => e.symm ▸ k,fun k => ⟨_,rfl,k⟩⟩

theorem possible_iff (v i s q cs) :
    (∃ b, (review v i s q).assess cs = some b ∧ b.allows true = true) ↔
    ∃ f e ys w u, Published v i s q f e ys w u ∧
      Together q (claims s q ⟨ys,w,u⟩) cs := by
  apply (allowed_iff _ _).trans
  constructor
  · rintro ⟨⟨ys,w,u⟩,m,k⟩
    obtain ⟨f,e,h⟩ := (results_iff ..).mp m
    exact ⟨f,e,ys,w,u,h,k⟩
  · rintro ⟨f,e,ys,w,u,h,k⟩
    exact ⟨_,(results_iff ..).mpr ⟨f,e,h⟩,k⟩

end Dogma.AncillaryExpense
