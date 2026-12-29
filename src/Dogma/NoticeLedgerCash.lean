import Dogma.NoticeLedgerScope
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4500
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.NoticeLedger
open Life Life.Ledger Mixed Revision Integrated
open Channel (keep)
open Common
open Bundle (Rated)




def ready (i : Integrated.Request) (q : Question) (d : Duty) (s : Packet) :=
  simultaneous i s && acceptable i q.discharge d s && !(options s).isEmpty

def scenarios (i : Integrated.Request) (f : File) (q : Question) (extra : List Letter) (d : Duty) :=
  (candidates f extra).filter fun xs => ready i q d (f.packet xs)

def decisions (i : Integrated.Request) (f : File) (q : Question) (extra : List Letter)
    (d : Duty) : Except Fault (List Channel.Decision) :=
  if !sufficient f q then .error .partialRecord
  else
    let us := scenarios i f q extra d
    if us.isEmpty then .error .clash
    else .ok (us.bind fun xs => Channel.choices i (f.packet xs) q)

def run (i : Integrated.Request) (f : File) (q : Question) (extra : List Letter := []) :
    Except Fault (Answer × Except Fault (List Channel.Decision)) :=
  if audit f then
    (read i f.raw q).map fun r => (r.obligation,decisions i f q extra r.obligation.duty)
  else .error .papers


def examine (i f q) (extra : List Letter := []) :=
  (Channel.examine i (File.raw f) q, (run i f q extra).map fun r =>
    (facts f .dispatch,facts f .delivery,r.1,r.2))

theorem prior (i f q extra) : (examine i f q extra).1=Channel.examine i f.raw q := rfl

theorem run_iff (i f q extra u r) :
    run i f q extra=.ok (u,r) ↔
    Valid f ∧ (∃ z, Record i f.raw q z u) ∧ decisions i f q extra u.duty=r := by
  constructor
  · intro h
    cases a : audit f with
    | false => simp [run,a] at h
    | true =>
      cases e : read i f.raw q with
      | error => simp [run,a,e,Except.map] at h
      | ok y =>
        obtain ⟨z,v,g⟩ := y
        simp only [run,a,if_true,e,Except.map,Except.ok.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨(audit_iff _).mp a,⟨z,((read_iff ..).mp e).1⟩,rfl⟩
  · rintro ⟨a,⟨z,r0⟩,rfl⟩
    have e := (read_iff ..).mpr ⟨r0,(rfl : casesOf i f.raw q=casesOf i f.raw q)⟩
    simp [run,(audit_iff _).mpr a,e,Except.map]

theorem partial_iff (i f q extra u) :
    run i f q extra=.ok (u,.error .partialRecord) ↔
    Valid f ∧ (∃ z, Record i f.raw q z u) ∧ ¬ Sufficient f q := by
  rw [run_iff,←sufficient_iff]
  cases e : sufficient f q <;> cases h : (scenarios i f q extra u.duty).isEmpty <;>
    simp [decisions,h,e]

def Permitted (i : Integrated.Request) (f : File) (q : Question) (extra : List Letter)
    (z : Integrated.Report) (u : Answer) (xs : List Letter) (ys : List Rated)
    (k : Series.Version) :=
  let s := f.packet xs
  Valid f ∧ Record i f.raw q z u ∧ Sufficient f q ∧ Completion f extra xs ∧
  OneCut i s ∧ Relevant i q.discharge u.duty s ∧ Admissible s ys ∧ Schedule s q z ys k

def showCase (i f q xs ys k) :=
  let s := File.packet f xs
  keep (display s q ys (packetAt i s q ys) k)

def Returns (i f q extra u t) :=
  ∃ ts, run i f q extra=.ok (u,.ok ts) ∧ t ∈ ts

private theorem choice_iff (i s q z u t) (r : Record i s q z u) :
    t ∈ Channel.choices i s q ↔
    ∃ ys k, Admissible s ys ∧ Schedule s q z ys k ∧
      keep (display s q ys (packetAt i s q ys) k)=t := by
  rw [Channel.mapped]

  have join (ys k) (a : Admissible s ys) :
      k ∈ Hearing.accepts s q (packetAt i s q ys) ↔ Schedule s q z ys k := by
    rw [←Channel.sameAccepts,←Channel.sameRun]
    have fullCase : Channel.Enough (Channel.minimal s) q := Or.inl rfl
    have eq := Channel.schedule_iff i (Channel.minimal s) q z
      (answer u.duty (Channel.minimal s)) ys (packetAt i s q ys) k
    exact ⟨fun h => (eq.mp ⟨Channel.baseline r,fullCase,a,rfl,h⟩).2.2.2.2,
      fun h => (eq.mpr ⟨Channel.baseline r,fullCase,a,rfl,h⟩).2.2.2.2⟩
  constructor
  · rintro ⟨ys,b,k,a,rfl,m,h⟩
    exact ⟨ys,k,a,(join ys k a).mp m,h⟩
  · rintro ⟨ys,k,a,w,h⟩
    exact ⟨ys,_,k,a,rfl,(join ys k a).mpr w,h⟩

private theorem decisions_iff (i f q extra d t) :
    (∃ ts, decisions i f q extra d=.ok ts ∧ t ∈ ts) ↔
    Sufficient f q ∧ ∃ xs ∈ scenarios i f q extra d, t ∈ Channel.choices i (f.packet xs) q := by
  rw [←sufficient_iff,←Joint.collect]
  cases e : sufficient f q with
  | false => simp [decisions,e]
  | true =>
    cases h : scenarios i f q extra d with
    | nil => simp [decisions,e,h,List.isEmpty]
    | cons => simp [decisions,e,h,List.isEmpty]

private theorem recordAt {i f q z u xs} (r : Record i (File.raw f) q z u)
    (c : OneCut i (f.packet xs)) (d : Relevant i q.discharge u.duty (f.packet xs)) :
    Record i (f.packet xs) q z (answer u.duty (f.packet xs)) :=
  ⟨c,r.2.1,r.2.2.1,r.2.2.2.1,d,rfl⟩



theorem scenario_iff (i f q extra u xs t) :
    (Valid f ∧ (∃ z, Record i f.raw q z u) ∧ Sufficient f q ∧
      xs ∈ scenarios i f q extra u.duty ∧ t ∈ Channel.choices i (f.packet xs) q) ↔
    ∃ z ys k, Permitted i f q extra z u xs ys k ∧ showCase i f q xs ys k=t := by
  constructor
  · rintro ⟨v,⟨z,r⟩,b,j,p⟩
    simp only [scenarios,List.mem_filter,candidates_iff,ready,Bool.and_eq_true,
      simultaneous_iff,relevant_iff] at j
    obtain ⟨a,⟨c,d⟩,_⟩ := j
    obtain ⟨ys,k,g,w,h⟩ := (choice_iff _ _ _ _ _ t (recordAt r c d)).mp p
    exact ⟨z,ys,k,⟨v,r,b,a,c,d,g,w⟩,h⟩
  · rintro ⟨z,ys,k,⟨v,r,b,a,c,d,g,w⟩,h⟩
    refine ⟨v,⟨z,r⟩,b,?_,(choice_iff _ _ _ _ _ t (recordAt r c d)).mpr ⟨ys,k,g,w,h⟩⟩
    simp only [scenarios,List.mem_filter,candidates_iff,ready,Bool.and_eq_true,
      simultaneous_iff,relevant_iff]
    refine ⟨a,⟨c,d⟩,?_⟩
    have m := (options_iff ..).mpr g
    cases e : options (f.packet xs) with
    | nil => rw [e] at m; contradiction
    | cons => rfl

theorem criterion (i f q extra u t) :
    Returns i f q extra u t ↔
    ∃ z xs ys k, Permitted i f q extra z u xs ys k ∧ showCase i f q xs ys k=t := by
  constructor
  · rintro ⟨ts,out,m⟩
    obtain ⟨v,r,e⟩ := (run_iff ..).mp out
    obtain ⟨b,xs,j,p⟩ := (decisions_iff ..).mp ⟨_,e,m⟩
    obtain ⟨z,g⟩ := (scenario_iff i f q extra u xs t).mp ⟨v,r,b,j,p⟩
    exact ⟨z,xs,g⟩
  · rintro ⟨z,xs,g⟩
    obtain ⟨v,r,b,j,p⟩ := (scenario_iff i f q extra u xs t).mpr ⟨z,g⟩
    obtain ⟨ts,e,m⟩ := (decisions_iff ..).mpr ⟨b,xs,j,p⟩
    exact ⟨ts,(run_iff ..).mpr ⟨v,r,e⟩,m⟩



theorem prior_iff (i f q u t) (a : Valid f) (g : Channel.Enough f.raw q) :
    Returns i f q [] u t ↔ ∃ ts, (Channel.examine i f.raw q).2=.ok (u,.ok ts) ∧ t ∈ ts := by
  rw [criterion,Channel.criterion]
  constructor
  · rintro ⟨z,xs,ys,k,⟨_,r,_,m,_,_,al,w⟩,eq⟩
    have e := noExtras m
    subst xs
    exact ⟨z,ys,_,k,(Channel.schedule_iff ..).mpr ⟨r,g,al,rfl,w⟩,eq⟩
  · rintro ⟨z,ys,b,k,h,eq⟩
    obtain ⟨r,_,al,rfl,w⟩ := (Channel.schedule_iff ..).mp h
    exact ⟨z,f.observed,ys,k,⟨a,r,preserves g,initial a _,r.1,r.2.2.2.2.1,al,w⟩,eq⟩

variable {i : Integrated.Request} {f : File} {q : Question} {extra xs : List Letter}
  {z : Integrated.Report} {u : Answer} {ys : List Rated} {k : Series.Version}



private theorem bridge (h : Permitted i f q extra z u xs ys k) :
    let s := f.packet xs
    Channel.Case i (Channel.minimal s) q z (answer u.duty (Channel.minimal s))
      ys (packetAt i s q ys) k := by
  obtain ⟨_,r,_,_,c,d,a,w⟩ := h
  exact (Channel.schedule_iff ..).mpr
    ⟨Channel.baseline (u:=answer u.duty (f.packet xs)) (recordAt r c d),Or.inl rfl,a,rfl,(Channel.sameRun ..).mpr w⟩

theorem oneBook (h : Permitted i f q extra z u xs ys k) :
    Integrated.evaluate i strict=.ok z ∧
    (∃ π, PlanCheck.Compatible z.answer π ∧ PlanCheck.Across i.input z.answer π) ∧
    docket i q.discharge f.raw=.ok u ∧ k.course≠[] ∧
    (showCase i f q xs ys k).expenses.map (fun x => x.event.source)=Series.sources z u.duty ∧
    inventory i q.discharge=.ok (k.course.map replay) := by
  obtain ⟨e,p,_,n,m,b⟩ := Channel.real (bridge h)
  have r := h.2.1
  refine ⟨e,p,(records ..).mpr ((checked ..).mpr
    ⟨z,u.duty,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2⟩),n,?_,b⟩
  simp only [showCase,keep,display,List.map_map]
  exact m

theorem onePayment (h : Permitted i f q extra z u xs ys k)
    {a b : Series.Entry} (m : a ∈ k.course) (n : b ∈ k.course)
    (diff : Series.origin a ≠ Series.origin b) {x y : Model.Recourse}
    (p : x ∈ a.history.actual.payments) (r : y ∈ b.history.actual.payments) :
    x.payment≠y.payment ∧ (q.unit=.together → x.path=y.path) :=
  Channel.noRepeat (bridge h) m n diff p r

theorem breach_iff (h : Permitted i f q extra z u xs ys k) :
    (showCase i f q xs ys k).breach=true ↔ Breach (f.packet xs) ys q.plan.notice.trigger :=
  (SeriesLink.missed_iff ..).trans (lapse _ _ _ h.2.2.2.2.2.2.1)

private theorem sameView (s q b) :
    ReturnToDebtor.view (Channel.minimal s) q b=ReturnToDebtor.view s q b := by
  funext a
  simp only [ReturnToDebtor.view,inspectLine,Hearing.rights,Channel.sameGate]

theorem paths_iff (h : Permitted i f q extra z u xs ys k) (p : Path) :
    p ∈ (showCase i f q xs ys k).together ↔
      ∀ x ∈ (showCase i f q xs ys k).expenses, ReturnToDebtor.Choice.Open x p := by
  simpa only [showCase,keep,display,Hearing.active,sameView,Channel.sameGate] using Channel.common (bridge h) p

theorem claim_iff (h : Permitted i f q extra z u xs ys k) {x}
    (m : x ∈ (showCase i f q xs ys k).expenses) (d c n r) :
    x.event.decision=.due d c n r ↔ ReturnToDebtor.claim x q.plan.trigger d c n r := by
  apply Channel.claims (bridge h)
  simpa only [showCase,keep,display,sameView] using m



theorem due_iff (i f q extra u) (condition : Channel.Decision → Prop) (j d c n r : Nat) :
    (∃ t, Returns i f q extra u t ∧ condition t ∧ ∃ x ∈ t.expenses,
      x.event.source=j ∧ x.event.decision=.due d c n r) ↔
    ∃ z xs ys k, Permitted i f q extra z u xs ys k ∧ condition (showCase i f q xs ys k) ∧
      ∃ x ∈ (showCase i f q xs ys k).expenses,
        x.event.source=j ∧ ReturnToDebtor.claim x q.plan.trigger d c n r := by
  constructor
  · rintro ⟨t,out,p,x,m,e,b⟩
    obtain ⟨z,xs,ys,k,h,rfl⟩ := (criterion ..).mp out
    exact ⟨z,xs,ys,k,h,p,x,m,e,(claim_iff h m ..).mp b⟩
  · rintro ⟨z,xs,ys,k,h,p,x,m,e,b⟩
    exact ⟨_,(criterion ..).mpr ⟨z,xs,ys,k,h,rfl⟩,p,x,m,e,(claim_iff h m ..).mpr b⟩

def possible (i f q extra) (p : Path) :=
  (run i f q extra).map fun r => (r.1,r.2.map fun ts =>
    ts.any (fun t => decide (p ∈ t.together)))

def assured (i f q extra) (p : Path) :=
  (run i f q extra).map fun r => (r.1,r.2.map fun ts => Channel.certifies ts p)

private theorem query_iff (i f q extra u) (g : List Channel.Decision → Bool) :
    ((run i f q extra).map fun r => (r.1,r.2.map g))=.ok (u,.ok true) ↔
    ∃ ts, run i f q extra=.ok (u,.ok ts) ∧ g ts=true := by
  cases run i f q extra with
  | error => simp [Except.map]
  | ok pair =>
    rcases pair with ⟨v,h⟩
    cases h <;> simp [Except.map,and_assoc]

theorem possible_iff (i f q extra u p) :
    possible i f q extra p=.ok (u,.ok true) ↔
    ∃ z xs ys k, Permitted i f q extra z u xs ys k ∧
      ∀ x ∈ (showCase i f q xs ys k).expenses, ReturnToDebtor.Choice.Open x p := by
  rw [possible,query_iff]
  simp only [List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨ts,out,t,m,g⟩
    obtain ⟨z,xs,ys,k,h,rfl⟩ := (criterion i f q extra u t).mp ⟨ts,out,m⟩
    exact ⟨z,xs,ys,k,h,(paths_iff h _).mp g⟩
  · rintro ⟨z,xs,ys,k,h,g⟩
    obtain ⟨ts,out,m⟩ := (criterion ..).mpr ⟨z,xs,ys,k,h,rfl⟩
    exact ⟨ts,out,_,m,(paths_iff h _).mpr g⟩

theorem assured_iff (i f q extra u p) :
    assured i f q extra p=.ok (u,.ok true) ↔
    (∃ z xs ys k, Permitted i f q extra z u xs ys k) ∧
    (∀ z xs ys k, Permitted i f q extra z u xs ys k →
      ∀ x ∈ (showCase i f q xs ys k).expenses, ReturnToDebtor.Choice.Open x p) := by
  rw [assured,query_iff]
  simp only [Channel.allWays]
  constructor
  · rintro ⟨ts,out,ne,all⟩
    constructor
    · cases ts with
      | nil => exact (ne rfl).elim
      | cons t ts =>
        obtain ⟨z,xs,ys,k,h,_⟩ := (criterion i f q extra u t).mp ⟨_,out,.head _⟩
        exact ⟨z,xs,ys,k,h⟩
    · intro z xs ys k h
      obtain ⟨vs,o,m⟩ := (criterion ..).mpr ⟨z,xs,ys,k,h,rfl⟩
      rw [out] at o
      cases o
      exact (paths_iff h _).mp (all _ m)
  · rintro ⟨⟨z,xs,ys,k,h⟩,all⟩
    obtain ⟨ts,out,m⟩ := (criterion ..).mpr ⟨z,xs,ys,k,h,rfl⟩
    refine ⟨ts,out,fun nil => ?_,?_⟩
    · rw [nil] at m; contradiction
    · intro t j
      obtain ⟨z',xs',ys',k',a,rfl⟩ := (criterion i f q extra u t).mp ⟨_,out,j⟩
      exact (paths_iff a _).mpr (all _ _ _ _ a)



theorem recordedAll {cut xs} (g : Dated cut xs) {x : Letter} (p : x ∈ xs) :
    recorded cut x.msg=true := by
  have a := g.2.2 x.msg.sent.time (Joint.collect.mpr ⟨x,p,.head _⟩)
  exact (Bool.or_eq_true ..).mpr (.inl a)

theorem address {r} (h : run i f q extra=.ok (u,r)) {x} (m : x ∈ f.observed) :
    Related u.duty f.cut x.msg := by
  obtain ⟨v,⟨_,a⟩,_⟩ := (run_iff ..).mp h
  exact (a.2.2.2.2.1.2.2.2.2.2 _ (List.mem_map_of_mem Letter.msg m) (recordedAll v.1 m)).2

def Before (cut t : Moment) (v : Trigger) (ls : List Letter) :=
  ∃ x ∈ ls, ∃ a, act cut x.msg v=some a ∧ a.time.earlier t=true

theorem observation {f : File} {xs ys} (g : Dated f.cut xs)
    (a : Admissible (f.packet xs) ys) (t v) :
    Bundle.occurred f.cut t v ys=true ↔ Before f.cut t v (entries v xs) := by
  have first : Bundle.occurred f.cut t v ys=true ↔ Before f.cut t v xs := by
    rw [Bundle.action]
    constructor
    · rintro ⟨y,m,b,e,l⟩
      have j := List.mem_map_of_mem Bundle.Rated.original m
      rw [Bundle.original a.1] at j
      obtain ⟨x,h,eq⟩ := List.mem_map.mp (List.mem_filter.mp j).1
      exact ⟨x,h,b,eq.symm ▸ e,l⟩
    · rintro ⟨x,m,b,e,l⟩
      have j : x.msg ∈ ys.map Bundle.Rated.original := by
        rw [Bundle.original a.1]
        exact List.mem_filter.mpr ⟨List.mem_map_of_mem Letter.msg m,recordedAll g m⟩
      obtain ⟨y,p,eq⟩ := List.mem_map.mp j
      exact ⟨y,p,b,eq.symm ▸ e,l⟩
  rw [first]
  cases v with
  | dispatch =>
    constructor
    · rintro ⟨x,p,h⟩; exact ⟨post x,List.mem_map_of_mem post p,h⟩
    · rintro ⟨y,m,h⟩
      obtain ⟨x,p,rfl⟩ := List.mem_map.mp m
      exact ⟨x,p,h⟩
  | delivery =>
    constructor
    · rintro ⟨x,p,b,e,l⟩
      refine ⟨x,List.mem_filter.mpr ⟨p,?_⟩,b,e,l⟩
      cases w : x.msg.got with
      | none => simp [act,arrival,w] at e
      | some => rfl
    · rintro ⟨x,p,h⟩
      exact ⟨x,(List.mem_filter.mp p).1,h⟩

def happened (a : Series.Entry) : Trigger → Bool
  | .dispatch => a.row.facts.sent
  | .delivery => a.row.facts.delivered

theorem atExpense (h : Permitted i f q extra z u xs ys k) {a : Series.Entry}
    (m : a ∈ k.course) (v : Trigger) :
    happened a v=true ↔ Before f.cut (atEvent a.history.e.second) v (entries v xs) := by
  rw [←observation h.2.2.2.1.2.1 h.2.2.2.2.2.2.1]
  have w := (Channel.responds (bridge h) m).1
  cases v
  · exact iff_of_eq (congrArg (· = true) w.1)
  · exact iff_of_eq (congrArg (· = true) w.2.1)



theorem paper_iff (h : Permitted i f q extra z u xs ys k) {a : Series.Entry}
    (m : a ∈ k.course) (v : Trigger) (seal : (f.copy v).scope.exhaustive=.yes) :
    happened a v=true ↔ ∃ p ∈ (f.copy v).papers,
      ∃ b, act f.cut p.entry.msg v=some b ∧ b.time.earlier (atEvent a.history.e.second)=true := by
  rw [atExpense h m v]
  simp only [Before,exactRows h.1 h.2.2.2.1.2 v seal,Copy.rows,List.mem_map]
  constructor
  · rintro ⟨_,⟨p,j,rfl⟩,l⟩;exact ⟨p,j,l⟩
  · rintro ⟨p,j,l⟩;exact ⟨_,⟨p,j,rfl⟩,l⟩

theorem noDelivery_iff (h : Permitted i f q extra z u xs ys k) {a : Series.Entry}
    (m : a ∈ k.course) (seal : f.incoming.scope.exhaustive=.yes) :
    a.row.facts.delivered=false ↔
    ¬ ∃ p ∈ f.incoming.papers, ∃ b, arrival f.cut p.entry.msg=some b ∧
      b.time.earlier (atEvent a.history.e.second)=true := by
  exact Bool.eq_false_iff.trans (not_congr (paper_iff h m .delivery seal))



def Personal (f : File) (a : Series.Entry) (test : Test) :=
  let unaware := (¬ ∃ p ∈ f.incoming.papers, ∃ b, arrival f.cut p.entry.msg=some b ∧
    b.time.earlier (atEvent a.history.e.second)=true) ∧ a.row.facts.otherKnowledge=false
  match test with
  | .literal => True
  | .unaware => unaware
  | .causal => unaware ∧ a.row.facts.avertible=true

theorem rights_iff (h : Permitted i f q extra z u xs ys k)
    {a : Series.Entry} (m : a ∈ k.course) :
    let s := f.packet xs
    let x := ReturnToDebtor.view s q (packetAt i s q ys) a
    let lapse := Breach s ys q.plan.notice.trigger
    x ∈ (showCase i f q xs ys k).expenses ∧
    (x.event.permitted.refund=true ↔ a.row.facts.noRetention=true ∧
      (q.basis≠.both ∨ lapse)) ∧
    (x.event.permitted.regress=true ↔ a.row.facts.noRetention=true ∧
      Bundle.prompt f.cut (atEvent a.history.e.second) q.plan.notice.trigger ys=false ∧
      Personal f a q.plan.notice.test ∧ (q.basis=.atExpense ∨ lapse)) := by
  have g := (Channel.responds (bridge h) m)
  have r := (Repeat.rights_iff ..).mp g.2.1
  have b := (narrow_iff (f.packet xs) q (digest (f.packet xs).asOf ys) a.row.rights _).mp rfl
  have eq := Inbox.lapse _ _ q.plan.notice.trigger h.2.2.2.2.2.2.1
  refine ⟨List.mem_map_of_mem _ m,?_,?_⟩
  · exact b.1.trans (and_congr r.1 (or_congr Iff.rfl eq))
  · apply b.2.trans
    rw [r.2,eq]
    have time : (match q.plan.notice.trigger with
      | Trigger.dispatch => a.row.facts.timelySend=false
      | .delivery => a.row.facts.timelyDelivery=false) ↔
      Bundle.prompt f.cut (atEvent a.history.e.second) q.plan.notice.trigger ys=false := by
      cases q.plan.notice.trigger
      · exact iff_of_eq (congrArg (· = false) g.1.2.2.1)
      · exact iff_of_eq (congrArg (· = false) g.1.2.2.2)
    rw [and_assoc,and_assoc]
    refine and_congr Iff.rfl (and_congr time (and_congr ?_ Iff.rfl))
    have no (p : q.plan.notice.test≠.literal) :=
      noDelivery_iff h m (h.2.2.1.2.1 p)
    cases e : q.plan.notice.test with
    | literal => simp [Personal,and_assoc]
    | unaware => simp [Personal,no (by simp [e]),and_assoc]
    | causal => simp [Personal,no (by simp [e]),and_assoc]



theorem allCompatible (i f q u t) :
    (∃ extra, Returns i f q extra u t) ↔
    Valid f ∧ Sufficient f q ∧ ∃ z xs ys k,
      Record i f.raw q z u ∧ Compatible f xs ∧ OneCut i (f.packet xs) ∧
      Relevant i q.discharge u.duty (f.packet xs) ∧ Admissible (f.packet xs) ys ∧
      Schedule (f.packet xs) q z ys k ∧ showCase i f q xs ys k=t := by
  constructor
  · rintro ⟨extra,p⟩
    obtain ⟨z,xs,ys,k,⟨v,r,b,w,c,d,a,g⟩,e⟩ := (criterion ..).mp p
    exact ⟨v,b,z,xs,ys,k,r,w.2,c,d,a,g,e⟩
  · rintro ⟨v,b,z,xs,ys,k,r,w,c,d,a,g,e⟩
    obtain ⟨extra,sel⟩ := (extension_iff ..).mpr w
    exact ⟨extra,(criterion ..).mpr ⟨z,xs,ys,k,⟨v,r,b,sel,c,d,a,g⟩,e⟩⟩




theorem invariant {f' extra' z' u' xs' ys' k'}
    (a : Permitted i f q extra z u xs ys k)
    (b : Permitted i f' q extra' z' u' xs' ys' k')
    (same : Channel.Fixed q (f.packet xs) ys (f'.packet xs') ys')
    (outside : k.course.map Channel.context=k'.course.map Channel.context) :
    showCase i f q xs ys k=showCase i f' q xs' ys' k' := by
  have lift (v : Trigger) (h : Channel.Same v (f.packet xs) ys (f'.packet xs') ys') :
      Channel.Same v (Channel.minimal (f.packet xs)) ys (Channel.minimal (f'.packet xs')) ys' := by
    cases v <;> exact ⟨h.1,h.2⟩
  have law := Channel.invariant (bridge a) (bridge b)
    ⟨lift _ same.1,fun p => lift _ (same.2 p)⟩ outside
  have expiry (s : Packet) (l : Common.Pair.Letter) (v : Trigger) :
      missed (Channel.minimal s) l v=missed s l v := by cases v <;> rfl
  simpa only [showCase,keep,display,Hearing.active,sameView,Channel.sameGate,expiry] using law

end Dogma.Repeat.Immediate.SeriesLink.Inbox.NoticeLedger
