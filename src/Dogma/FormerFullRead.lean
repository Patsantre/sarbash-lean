import Dogma.FormerFullMail
set_option autoImplicit false
namespace Dogma.Cession.Mail.WithoutLetter.Common.FormerFull
open Outcomes Original Bank.Remainder



structure Version where
  book : Book
  reply : Common.Reply
  received : Bool
  earlier : Bool
  former : Bool
  proved : Bool
  deriving Repr, DecidableEq

def report (q : Case) (m : Move) (b : Box) (u : Book) : Version :=
  let a := u.state.current
  ⟨u,⟨m,a.b.debtor,a.b.creditor,a.b.object,a.terms.due.through q.date,
    decideProof b m q.date a.b.units .yes⟩,
    seen b q.date m,priorDelivery b q.date m,Demand.old b q.date m,
    b.evidence.any (adequate m q.date)⟩

def OnCourse (q : Case) (m : Move) (b : Box) (p : Schedule) (v : Version) :=
  Completion q m b ∧ Consistent b p ∧ Course (addMail q b) p v.book ∧
  Justifies (addMail q b) v.book v.reply ∧
  (v.received = true ↔ Heard b m q.date) ∧
  (v.earlier = true ↔ ∃ l ∈ b.letters, Concerns b.view m l ∧
    ∃ d, l.reached = some d ∧ l.sent.through d = true ∧ d.earlier q.date = true) ∧
  (v.former = true ↔ Demand.OldLetter b q.date m) ∧
  (v.proved = true ↔ Demand.Shown b q.date m)

def Possible (q : Case) (v : Version) :=
  ∃ m, Facts q m ∧ ∃ b p, OnCourse q m b p v

theorem atBook {q m b u p} (h : Facts q m) (g : Completion q m b)
    (a : Course (addMail q b) p u) : Preserved q.right m u := by
  obtain ⟨v,k,w⟩ := runs h g p
  cases Option.some.inj (k.symm.trans a)
  exact w

theorem fromBook {q m b u p} (h : Facts q m) (g : Completion q m b)
    (a : Course (addMail q b) p u) :
    inquiry (addMail q b) u = some (report q m b u).reply := by
  have k := (atBook h g a).1
  have d : datesIn b q.date [m] = true := by
    rw [chainDates]; simpa using g.2.2.2.1
  simp only [inquiry,addMail,k,d,and_self,if_true,report]
  rfl

theorem onCourse_iff {q m} (h : Facts q m) (b p v) :
    OnCourse q m b p v ↔
      Completion q m b ∧ Consistent b p ∧ ∃ u, Course (addMail q b) p u ∧ report q m b u = v := by
  constructor
  · rintro ⟨g,k,a,r,s,l,o,f⟩
    have rp := Option.some.inj ((fromBook h g a).symm.trans ((inquiry_iff ..).mpr r))
    exact ⟨g,k,_,a,by
      have e : seen b q.date m = v.received :=
        Bool.eq_iff_iff.mpr ((notified ..).trans s.symm)
      have j : priorDelivery b q.date m = v.earlier :=
        Bool.eq_iff_iff.mpr ((Fiction.prior_iff ..).trans l.symm)
      have z := Bool.eq_iff_iff.mpr ((Demand.old_iff ..).trans o.symm)
      have w := Bool.eq_iff_iff.mpr ((Demand.shown_iff ..).trans f.symm)
      change Version.mk v.book (report q m b v.book).reply _ _ _ _ = v
      rw [rp,e,j,z,w]⟩
  · rintro ⟨g,k,u,a,rfl⟩
    exact ⟨g,k,a,(inquiry_iff ..).mp (fromBook h g a),notified ..,Fiction.prior_iff ..,
      Demand.old_iff ..,Demand.shown_iff ..⟩

theorem stable {q m b c} (e : Same q m b c) (db : ConsistentDates b m q.date)
    (dc : ConsistentDates c m q.date) (u) :
    report q m b u = report q m c u := by
  have clearEq : clear b q.date m = clear c q.date m := by
    change (Demand.old b q.date m || b.evidence.any (adequate m q.date)) =
      (Demand.old c q.date m || c.evidence.any (adequate m q.date))
    rw [e.old,e.shown]
  simp only [report,decideProof,Demand.decideAt,wait,e.got _ (.head _),e.prior _ (.head _),
    clearEq,e.old,e.shown,(sequence_iff ..).mpr db,(sequence_iff ..).mpr dc]

def records (q : Case) (m : Move) (b : Box) : List Version :=
  (alternatives q.right b q.date q.moves).bind fun z =>
    match z with | none => [] | some u => [report q m b u]

theorem records_iff {q m b} (h : Facts q m) (g : Completion q m b) (v) :
    v ∈ records q m b ↔ ∃ p, OnCourse q m b p v := by
  rw [records,Joint.collect]
  constructor
  · rintro ⟨_|u,i,w⟩
    · cases w
    simp only [List.mem_cons,List.not_mem_nil,or_false] at w
    obtain ⟨_,p,k,a⟩ := (reachable ..).mp i
    exact ⟨p,(onCourse_iff h ..).mpr ⟨g,k,u,a,w.symm⟩⟩
  · rintro ⟨p,k⟩
    obtain ⟨_,l,u,a,rfl⟩ := (onCourse_iff h ..).mp k
    exact ⟨some u,(reachable ..).mpr ⟨h.1,p,l,a⟩,.head _⟩

def versions (q : Case) : List Version :=
  match check q with
  | none => []
  | some m => (boxes q m).bind (records q m)

theorem versions_iff (q v) : v ∈ versions q ↔ Possible q v := by
  constructor
  · intro i
    unfold versions at i
    cases w : check q with
    | none => rw [w] at i; cases i
    | some m =>
      rw [w] at i
      have h := (check_iff ..).mp w
      obtain ⟨b,g,a⟩ := Joint.collect.mp i
      exact ⟨m,h,b,(records_iff h (boxes_ok h g) _).mp a⟩
  · rintro ⟨m,h,b,p,k⟩
    obtain ⟨g,l,u,a,rfl⟩ := (onCourse_iff h ..).mp k
    obtain ⟨c,i,e⟩ := represented h g
    have ok := boxes_ok h i
    obtain ⟨s,j⟩ := aligned e l
    obtain ⟨v,pb,pc,_⟩ := paired h g.2.2.2.1 ok.2.2.2.1 j
    cases Option.some.inj (pb.symm.trans a)
    rw [versions,(check_iff ..).mpr h]
    exact Joint.collect.mpr ⟨c,i,(records_iff h ok _).mpr
      ⟨_,(onCourse_iff h ..).mpr ⟨ok,s,_,pc,(stable e g.2.2.2.1 ok.2.2.2.1 _).symm⟩⟩⟩

theorem exists_version {q m b p} (h : Facts q m) (g : Completion q m b) (l : Consistent b p) :
    ∃ v, OnCourse q m b p v ∧ v ∈ versions q := by
  obtain ⟨u,a,_⟩ := runs h g p
  have w := (onCourse_iff h b p _).mpr ⟨g,l,u,a,rfl⟩
  exact ⟨_,w,(versions_iff ..).mpr ⟨m,h,b,p,w⟩⟩

theorem populated (q) : versions q ≠ [] ↔ ∃ m, Facts q m := by
  constructor
  · intro n
    cases a : check q with
    | none => exact (n (by rw [versions,a])).elim
    | some m => exact ⟨m,(check_iff ..).mp a⟩
  · rintro ⟨m,h⟩
    obtain ⟨_,_,i⟩ := exists_version h (Original.first h.2.2.1) (constant _)
    intro k; rw [k] at i; cases i

variable {α : Type} [DecidableEq α]

def common (q : Case) (f : Version → α) : Option α :=
  match versions q with
  | [] => none
  | u::us => if us.all (fun v => decide (f v = f u)) then some (f u) else none

private theorem all_values (q : Case) (f : Version → α) (d : α) :
    common q f = some d ↔ versions q ≠ [] ∧ ∀ v ∈ versions q, f v = d := by
  unfold common
  cases versions q with
  | nil => simp
  | cons u us =>
    rw [and_iff_right (by simp : u::us ≠ [])]
    simp only [List.all_eq_true,decide_eq_true_eq]
    constructor
    · intro g
      split at g <;> try contradiction
      rename_i a
      cases g
      intro v i
      rcases List.mem_cons.mp i with rfl|i
      · rfl
      · exact a v i
    intro w
    have eq : ∀ v ∈ us, f v = f u := fun v i => (w _ (.tail _ i)).trans (w _ (.head _)).symm
    rw [if_pos eq]
    exact congrArg some (w _ (.head _))

theorem common_iff (q : Case) (f : Version → α) (d : α) :
    common q f = some d ↔ (∃ m, Facts q m) ∧ ∀ v, Possible q v → f v = d := by
  simp only [all_values,populated,versions_iff]

theorem refusal_iff {q m} (h : Facts q m) (f : Version → α) :
    common q f = none ↔ ∃ u v, Possible q u ∧ Possible q v ∧ f u ≠ f v := by
  constructor
  · intro e
    obtain ⟨u,_,i⟩ := exists_version h (Original.first h.2.2.1) (constant _)
    have w := (versions_iff ..).mp i
    apply Classical.byContradiction
    intro bad
    have same (v) (j : Possible q v) : f v = f u :=
      Classical.byContradiction fun n => bad ⟨v,u,j,w,n⟩
    have k := (common_iff ..).mpr ⟨⟨m,h⟩,same⟩
    rw [e] at k; contradiction
  · rintro ⟨u,v,l,k,n⟩
    cases e : common q f with
    | none => rfl
    | some d =>
      have a := ((common_iff ..).mp e).2
      exact (n ((a u l).trans (a v k).symm)).elim

theorem unique {q m n} (a : Facts q m) (b : Facts q n) : m = n :=
  Option.some.inj (((check_iff ..).mpr a).symm.trans ((check_iff ..).mpr b))

theorem across {q m} (h : Facts q m) (d) :
    common q Version.reply = some d ↔
      ∀ b, Completion q m b → Common.read (addMail q b) = some d := by
  rw [common_iff]
  constructor
  · rintro ⟨_,all⟩ b g
    apply (Common.read_iff ..).mpr
    refine ⟨h.1,?_⟩
    intro p k
    obtain ⟨v,w,i⟩ := exists_version h g k
    rw [← all v ((versions_iff ..).mp i)]
    exact ⟨_,w.2.2.1,w.2.2.2.1⟩
  · intro all
    refine ⟨⟨m,h⟩,?_⟩
    rintro v ⟨n,k,b,p,a⟩
    cases unique h k
    have w := Common.each (all b a.1) a.2.1 a.2.2.1
    exact Option.some.inj (((inquiry_iff ..).mpr a.2.2.2.1).symm.trans ((inquiry_iff ..).mpr w))


def read (q : Case) :=
  if (check q).isSome then common q Version.reply else Original.read q

theorem read_iff {q m} (h : Facts q m) (d) :
    read q = some d ↔ ∀ b, Completion q m b → ∀ p, Consistent b p →
      ∃ u, Course (addMail q b) p u ∧ Justifies (addMail q b) u d := by
  rw [read,(check_iff ..).mpr h,if_pos (show (some m).isSome = true from rfl),across h]
  simp only [Common.read_iff,show ∀ b, Trace.Admissible
    (atDate (addMail q b).date (addMail q b).moves) from fun _ => h.1,true_and]
  rfl

theorem closed {q} (c : q.inventory = .yes) : read q = Common.read q := by
  cases e : check q with
  | none => simp [read,e,Original.read,c]
  | some m =>
    have h := (check_iff ..).mp e
    have self : addMail q q.mail = q := by simp [addMail,← c]
    have eq (d) : read q = some d ↔ Common.read q = some d := by
      rw [read,e,if_pos (show (some m).isSome = true from rfl),across h]
      constructor
      · intro a; simpa only [self] using a _ (Original.first h.2.2.1)
      intro a b g; rw [g.2.2.2.2 c,self]; exact a
    cases j : read q with
    | some d => exact ((eq d).mp j).symm
    | none =>
      cases k : Common.read q with
      | none => rfl
      | some d => have y := (eq d).mpr k; rw [j] at y; contradiction

theorem old {q d} (a : Original.read q = some d) : read q = some d := by
  by_cases c : q.inventory = .yes
  · rw [closed c]; simpa only [Original.read,if_pos c] using a
  rw [Original.read,if_neg c,Original.allCompletions] at a
  obtain ⟨o,g,_,all⟩ := a
  have h := previous g
  rw [read,(check_iff ..).mpr h,if_pos (show (some o.move).isSome = true from rfl),across h]
  exact all



def Version.amount (v : Version) := v.book.state.current.b.units
def Version.waiting (v : Version) : Option Bool :=
  match v.reply.defence with | .decided w _ => some w | _ => none

def Version.exposure (v : Version) : Option Person :=
  if v.amount = 0 ∨ v.received = true then none else some v.reply.move.next

def Alive (q : Case) := ∀ v, Possible q v → 0 < v.amount
def PaidOff (q : Case) := ∀ v, Possible q v → v.amount = 0

def response (q : Case) (m : Move) (d : Defence) : Common.Reply :=
  ⟨m,q.right.b.debtor,m.next,q.right.b.object,q.right.terms.due.through q.date,d⟩

theorem version_at {q m v} (h : Facts q m) (a : Possible q v) :
    ∃ b p, OnCourse q m b p v := by
  obtain ⟨n,k,u⟩ := a
  cases unique h k
  exact u

theorem fields {q m b p v} (h : Facts q m) (k : OnCourse q m b p v) :
    v.reply = response q m (decideProof b m q.date v.amount .yes) ∧
    v.book.state.current.b.creditor = m.next ∧ v.book.state.history = [m] ∧
    (v.exposure = some m.next ↔ 0 < v.amount ∧ ¬Heard b m q.date) ∧
    (v.waiting = some true ↔ 0 < v.amount ∧ ¬Demand.OldLetter b q.date m ∧
      ¬Demand.Shown b q.date m) := by
  have eq : v.reply = response q m (decideProof b m q.date v.amount .yes) := by
    obtain ⟨w,_,u,a,rfl⟩ := (onCourse_iff h ..).mp k
    have prop := (atBook h w a).2.2
    change Common.Reply.mk m u.state.current.b.debtor u.state.current.b.creditor
      u.state.current.b.object (u.state.current.terms.due.through q.date)
      (decideProof b m q.date u.state.current.b.units .yes) =
      response q m (decideProof b m q.date u.state.current.b.units .yes)
    rw [prop]; rfl
  have st := atBook h k.1 k.2.2.1
  refine ⟨eq,by rw [st.2.2],st.1,?_,?_⟩
  · rw [Version.exposure,eq,← k.2.2.2.2.1]
    simp [response,Nat.pos_iff_ne_zero]
  · rw [Version.waiting,eq]
    by_cases zero : v.amount = 0
    · simp [response,decideProof,zero]
    simp [response,decideProof,zero,(sequence_iff ..).mpr k.1.2.2.2.1,
      Nat.pos_iff_ne_zero,← WithoutLetter.delay]

theorem settled_iff {q m} (h : Facts q m) :
    read q = some (response q m .settled) ↔ PaidOff q := by
  rw [read,(check_iff ..).mpr h,if_pos (show (some m).isSome = true from rfl),
    common_iff,and_iff_right (show ∃ m, Facts q m from ⟨m,h⟩)]
  apply forall_congr'
  intro v
  apply forall_congr'
  intro i
  obtain ⟨b,p,k⟩ := version_at h i
  rw [(fields h k).1]
  simp only [response,Common.Reply.mk.injEq,true_and,decide_iff,Justified]

theorem excluded_iff {q m} (h : Facts q m) :
    read q = some (response q m (.decided false (some .excluded))) ↔
      Alive q ∧ Demand.OldLetter q.mail q.date m := by
  rw [read,(check_iff ..).mpr h,if_pos (show (some m).isSome = true from rfl),
    common_iff,and_iff_right (show ∃ m, Facts q m from ⟨m,h⟩)]
  constructor
  · intro all
    have pick {v b p} (k : OnCourse q m b p v) :
        0 < v.amount ∧ Demand.OldLetter b q.date m := by
      have w := all v ⟨m,h,b,p,k⟩
      rw [(fields h k).1] at w
      have e := (decide_iff ..).mp (congrArg Common.Reply.defence w :
        decideProof b m q.date v.amount .yes = .decided false (some .excluded))
      exact ⟨e.1,e.2.2.2.2.2⟩
    obtain ⟨v,w,_⟩ := exists_version h (Original.first h.2.2.1) (constant _)
    refine ⟨?_,(pick w).2⟩
    intro u j
    obtain ⟨b,p,k⟩ := version_at h j
    exact (pick k).1
  · rintro ⟨live,o⟩ v i
    obtain ⟨b,p,k⟩ := version_at h i
    have j := Original.original k.1 o
    obtain ⟨l,r,e,_⟩ := id j
    rw [(fields h k).1]
    apply congrArg (response q m)
    exact (decide_iff ..).mpr ⟨live v i,rfl,k.1.2.2.2.1,
      iff_of_false Bool.false_ne_true (fun x => x.1 j),⟨l,r,e⟩,j⟩

theorem waiting_iff {q m} (h : Facts q m) :
    common q Version.waiting = some (some false) ↔
      Alive q ∧ (Demand.OldLetter q.mail q.date m ∨ Demand.Shown q.mail q.date m) := by
  have test {b p v} (k : OnCourse q m b p v) :
      v.waiting = some false ↔ 0 < v.amount ∧
        (Demand.OldLetter b q.date m ∨ Demand.Shown b q.date m) := by
    rw [Version.waiting,(fields h k).1]
    by_cases zero : v.amount = 0
    · simp [response,decideProof,zero]
    simp [response,decideProof,zero,(sequence_iff ..).mpr k.1.2.2.2.1,Nat.pos_iff_ne_zero,
      established,Demand.OldLetter,Demand.Shown]
  rw [common_iff,and_iff_right (show ∃ m, Facts q m from ⟨m,h⟩)]
  constructor
  · intro all
    obtain ⟨v,w,i⟩ := exists_version h (Original.first h.2.2.1) (constant _)
    refine ⟨?_,((test w).mp (all v ((versions_iff ..).mp i))).2⟩
    intro u j
    obtain ⟨b,p,k⟩ := version_at h j
    exact ((test k).mp (all u j)).1
  rintro ⟨live,j⟩ v i
  obtain ⟨b,p,k⟩ := version_at h i
  apply (test k).mpr
  refine ⟨live v i,j.imp (Original.original k.1) ?_⟩
  rintro ⟨w,l,e⟩
  exact ⟨w,k.1.2.2.1 w l,e⟩

theorem put_old {q m} (h : Facts q m) (op : q.inventory ≠ .yes) :
    ∃ b, Completion q m b ∧ Demand.OldLetter b q.date m := by
  refine ⟨_,put_ok h op (active h).1 m.old,(Demand.old_iff ..).mp ?_⟩
  rw [(put_seen _ _ _ _ _ (.inl rfl) (active h).1).2.2]
  simp [Moment.through]



theorem open_iff {q m} (h : Facts q m) (op : q.inventory ≠ .yes) (d) :
    read q = some d ↔
    (PaidOff q ∧ d = response q m .settled) ∨
    (Alive q ∧ Demand.OldLetter q.mail q.date m ∧
      d = response q m (.decided false (some .excluded))) := by
  constructor
  · intro a
    obtain ⟨b,g,prev⟩ := put_old h op
    obtain ⟨v,k,_⟩ := exists_version h g (constant _)
    have j := (read_iff h d).mp a b g _ (constant _)
    obtain ⟨u,l,r⟩ := j
    cases Option.some.inj (l.symm.trans k.2.2.1)
    have e := Option.some.inj (((inquiry_iff ..).mpr r).symm.trans
      ((inquiry_iff ..).mpr k.2.2.2.1))
    rw [(fields h k).1] at e
    by_cases z : v.amount = 0
    · rw [(decide_iff ..).mpr (show Justified b m q.date v.amount .yes .settled from z)] at e
      exact .inl ⟨(settled_iff h).mp (a.trans (congrArg some e)),e⟩
    obtain ⟨x,i,t,_⟩ := id prev
    have defn : decideProof b m q.date v.amount .yes = .decided false (some .excluded) :=
      (decide_iff ..).mpr ⟨Nat.pos_of_ne_zero z,rfl,g.2.2.2.1,
        iff_of_false Bool.false_ne_true (fun f => f.1 prev),⟨x,i,t⟩,prev⟩
    rw [defn] at e
    obtain ⟨y,o⟩ := (excluded_iff h).mp (a.trans (congrArg some e))
    exact .inr ⟨y,o,e⟩
  · rintro (⟨a,rfl⟩|⟨a,k,rfl⟩)
    · exact (settled_iff h).mpr a
    exact (excluded_iff h).mpr ⟨a,k⟩



open NoticeRisk (Post)
open NoticeRisk.Subject (Passing)



def emptyPost : Post := ⟨.yes,[],[]⟩

theorem noPayment_iff (x : Passing) (f t) :
    check (file x f t []) = some x.m ↔
    Full x.r x.m x.cause x.permission ∧ x.m.date.through t = true ∧
    f.inventory ≠ .conflict ∧ ConsistentDates f.box x.m t := by
  cases w : x.m.date.through t <;>
    simp [check,checkRows,atDate,file,start,w,Trace.ordered,full_iff,payments,sequence_iff,
      bne_iff_ne,and_assoc,and_left_comm,and_comm]

private theorem noMoves {x : Passing} {f t} (k : check (file x f t []) = some x.m)
    (p : Schedule) :
    Course (addMail (file x f t []) f.box) p ⟨Fiction.opened x.r x.m,[]⟩ := by
  obtain ⟨g,a,_⟩ := (noPayment_iff ..).mp k
  simp only [Course,addMail,file,atDate,List.map_nil,List.filter_cons,start,a,if_true,
    List.filter_nil,initial,play,Option.bind,stage,next,beginAt,bne_self_eq_false,
    if_false,and_self]
  change (transfer (beginAt x.r) x.m x.cause x.permission).map (fun s => Book.mk s []) = _
  rw [opened g]; rfl



theorem snapshot {x : Passing} {f t} (k : check (file x f t []) = some x.m)
    (closed : f.inventory = .yes) :
    let q := file x f t []
    let v := report q x.m f.box ⟨Fiction.opened x.r x.m,[]⟩
    common q id = some v ∧ v.amount = x.r.b.units ∧
    v.exposure = (NoticeRisk.position x.m t f).bearer ∧
    v.reply = response q x.m (.decided (NoticeRisk.position x.m t f).canWithhold
      ((NoticeRisk.position x.m t f).onLetter.map (·.byAuthor))) := by
  have h := (check_iff ..).mp k
  have n : x.r.b.units ≠ 0 := Nat.ne_of_gt (active h).2.2
  have dates := (sequence_iff ..).mpr ((noPayment_iff ..).mp k).2.2.2
  refine ⟨(common_iff ..).mpr ⟨⟨_,h⟩,?_⟩,rfl,?_,?_⟩
  · intro u i
    obtain ⟨b,p,w⟩ := version_at h i
    obtain ⟨g,_,z,a,rfl⟩ := (onCourse_iff h ..).mp w
    have eq : b = f.box := g.2.2.2.2 closed
    subst b
    cases Option.some.inj (a.symm.trans (noMoves k p))
    rfl
  · simp [Version.exposure,Version.amount,report,Fiction.opened,file,NoticeRisk.position,n]
  · cases a : seen f.box t x.m <;>
      simp [response,report,file,Fiction.opened,decideProof,NoticeRisk.position,n,dates,a]

theorem empty_iff (x : Passing) (t) :
    (∃ v, v ∈ versions (file x emptyPost t []) ∧
      v.book = ⟨Fiction.opened x.r x.m,[]⟩ ∧ v.amount = x.r.b.units ∧
      v.exposure = some x.m.next ∧ v.received = false ∧
      v.reply = response (file x emptyPost t []) x.m (.decided true none)) ↔
    Full x.r x.m x.cause x.permission ∧ x.m.date.through t = true := by
  let q := file x emptyPost t []
  constructor
  · rintro ⟨v,i,_⟩
    obtain ⟨m,h,_⟩ := (versions_iff ..).mp i
    have w := (check_iff ..).mpr h
    have eq : x.m = m := by
      cases a : x.m.date.through t <;> simp [check,atDate,file,start,a,checkRows] at w
      exact w.2
    rw [← eq] at w
    have a := (noPayment_iff ..).mp w
    exact ⟨a.1,a.2.1⟩
  · rintro ⟨g,a⟩
    have h : Facts q x.m := (check_iff ..).mp ((noPayment_iff ..).mpr
      ⟨g,a,by decide,by simp [ConsistentDates,emptyPost,NoticeRisk.Post.box]⟩)
    let u : Book := ⟨Fiction.opened x.r x.m,[]⟩
    have pay : Course (addMail q q.mail) (fun _ => q.mail) u :=
      noMoves (x:=x) (f:=emptyPost) (t:=t) ((check_iff ..).mpr h) _
    have j := (onCourse_iff h q.mail _ _).mpr ⟨Original.first h.2.2.1,constant _,u,pay,rfl⟩
    have pos : x.r.b.units ≠ 0 := Nat.ne_of_gt (active h).2.2
    refine ⟨_,(versions_iff ..).mpr ⟨_,h,_,_,j⟩,rfl,rfl,?_,rfl,?_⟩
    · exact ((fields h j).2.2.2.1).mpr ⟨(active h).2.2,by
        simp [Heard,q,file,emptyPost,NoticeRisk.Post.box]⟩
    rw [(fields h j).1]
    change response q x.m (decideProof emptyPost.box x.m t x.r.b.units .yes) = _
    rw [decideProof,if_neg pos]; rfl

theorem formerRisk_iff (x : Passing) (t) (p : Person) :
    (∃ z, NoticeRisk.Subject.inspect x t emptyPost = some z ∧ z.bearer = some p) ↔
    (∃ s, Change x.r (NoticeRisk.Subject.event x) x.m.date x.permission s) ∧
      x.m.date.earlier t = true ∧ p = x.m.next := by
  have quiet : NoticeRisk.SilentAt x.m t emptyPost := by
    simp [NoticeRisk.SilentAt,emptyPost]
  constructor
  · rintro ⟨z,h,k⟩
    have a := ((NoticeRisk.Subject.inspect_iff ..).mp h).1
    exact ⟨a.1,a.2,((NoticeRisk.Subject.risk_iff h p).mp k).1⟩
  · rintro ⟨a,g,rfl⟩
    have w := (NoticeRisk.Subject.inspect_iff x t emptyPost _).mpr
      ⟨⟨a,g⟩,⟨rfl,by simp [ConsistentDates,emptyPost,NoticeRisk.Post.box],.inl quiet⟩,rfl⟩
    exact ⟨_,w,(NoticeRisk.Subject.risk_iff w _).mpr ⟨rfl,quiet⟩⟩



theorem strictRisk_iff {x : Passing} {f t}
    (k : check (file x f t []) = some x.m) (c : f.inventory = .yes) :
    NoticeRisk.Subject.inspect x t f = none ↔ x.m.date.earlier t = false ∨ undecided f.box t x.m = true := by
  obtain ⟨⟨s,g,_⟩,_,_,d⟩ := (noPayment_iff ..).mp k
  have w : NoticeRisk.Subject.act x = some s := (change_iff ..).mpr g
  simp only [NoticeRisk.Subject.inspect,w,NoticeRisk.complete,c,(sequence_iff ..).mpr d]
  cases x.m.date.earlier t <;> cases undecided f.box t x.m <;> simp [guard]

theorem completion_iff (x : Passing) (f g : Post) (t ys) (yes : g.inventory = .yes) :
    Completion (file x f t ys) x.m g.box ↔ NoticeRisk.Subject.Known.Extends x.m t f g := by
  cases f; cases g
  simp_all [Completion,file,NoticeRisk.Subject.Known.Extends,NoticeRisk.Post.box,and_assoc,and_left_comm,and_comm]



theorem binding_iff {q m b p v} (h : Facts q m) (g : OnCourse q m b p v) :
    (target b q.date q.right.b.creditor [m] = m.next ↔ v.received = true) ∧
    (v.received = true ↔ ∃ l ∈ b.letters, Effective b.view m q.date l) ∧
    (v.earlier = true ↔ ∀ s, Consistent b s → seen (s q.date) q.date m = true) := by
  have diff := (active h).2.1
  have e : seen b q.date m = v.received :=
    Bool.eq_iff_iff.mpr ((notified ..).trans g.2.2.2.2.1.symm)
  refine ⟨?_,g.2.2.2.2.1,?_⟩
  · rw [← e,diff.2.2.2.1]; cases w : seen b q.date m <;>
      simp [target,last,w,diff.2.2.2.2.1]
  have a : priorDelivery b q.date m = v.earlier :=
    Bool.eq_iff_iff.mpr ((Fiction.prior_iff ..).trans g.2.2.2.2.2.1.symm)
  rw [← a]
  refine ⟨fun k s j => (j _ _).1 k,?_⟩
  intro all
  have y := all (fun t => sample b t none) (fun _ => trialAllowed _ _ _)
  simpa [inSample] using y




def eligible (r : Right) (m : Move) (y : Item Delivery) (heard : Bool) :=
  {r.b with creditor:=m.next}.direct y || (!heard && r.b.direct y)

def total (r : Right) (m : Move) (got : Moment → Bool) : Series → Nat
  | [] => 0
  | ⟨_,_,_,.pass ..⟩::xs => total r m got xs
  | ⟨i,k,t,.pay d⟩::xs =>
    (if eligible r m ⟨i,k,t,d⟩ (got t) then d.units else 0) + total r m got xs

def rest (q : Case) (m : Move) (got : Moment → Bool) :=
  q.right.b.units - total q.right m got (atDate q.date q.moves)

private theorem paidStep {r m u} (inv : Preserved r m u) (b : Box) (y : Item Delivery) :
    (consume b u.state y).current.b.units = u.state.current.b.units -
      (if eligible r m y (seen b y.time m) then y.what.units else 0) := by
  have flag : (participant u.state y && addressee b u.state y) =
      eligible r m y (seen b y.time m) := by
    cases e : seen b y.time m <;>
      simp only [participant,addressee,eligible,inv.1,inv.2.1,target,last,e,Bond.direct] <;>
      rw [inv.2.2] <;> cases y.what.recipient == m.next <;>
      cases y.what.recipient == r.b.creditor <;> simp
  change u.state.current.b.units - discharge b u.state y = _
  rw [discharge,flag]
  split <;> omega

private theorem sumPlay {r m u xs b p v} (inv : Preserved r m u)
    {t} (k : Payments r.b.deal t xs)
    (a : play b p (some u) xs = some v) :
    v.state.current.b.units = u.state.current.b.units -
      total r m (fun t => seen (p t) t m) xs := by
  induction xs generalizing u with
  | nil =>
    cases a
    simp [total]
  | cons x xs ih =>
    obtain ⟨i,j,z,d⟩ := x
    obtain ⟨rfl,_,w,rfl⟩ := k _ (.head _)
    simp only [play,Option.bind] at a
    cases e : stage b (p z) u ⟨i,r.b.deal,z,.pay w⟩ with
    | none => rw [e,Outcomes.missing] at a; contradiction
    | some s =>
      rw [e] at a
      obtain ⟨_,_,st,_⟩ := Outcomes.receipt _ _ _ _ _ _ _ _ e
      have j : Preserved r m s := by
        unfold Preserved
        rw [st]
        refine ⟨inv.1,inv.2.1,?_⟩
        simp only [consume]
        rw [inv.2.2]
      rw [ih j (fun x y => k x (.tail _ y)) a,st,paidStep inv,total,Nat.sub_sub]

theorem amount_eq {q m b p v} (h : Facts q m) (w : OnCourse q m b p v) :
    v.amount = rest q m (fun t => seen (p t) t m) := by
  obtain ⟨_,_,_,c,a,xs,form,g,ps⟩ := h
  have e := w.2.2.1
  simp only [Course,addMail,form,start,play,initial,Option.bind,stage,next,beginAt,
    bne_self_eq_false,if_false,and_self,if_true] at e
  change play b p ((transfer (beginAt q.right) m c a).map (fun s => Book.mk s [])) xs = _ at e
  rw [opened g] at e
  rw [rest,form,start,total]
  exact sumPlay (r:=q.right) (m:=m) (u:=⟨Fiction.opened q.right m,[]⟩)
    ⟨rfl,rfl,rfl⟩ ps e

theorem rest_mono (q m) (g f : Moment → Bool)
    (le : ∀ t, g t = true → f t = true) : rest q m g ≤ rest q m f := by
  apply Nat.sub_le_sub_left
  generalize atDate q.date q.moves = xs
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨i,k,t,w⟩ := x
    cases w with
    | pass => exact ih
    | pay d =>
      rw [total,total]
      apply Nat.add_le_add _ ih
      have a := le t
      cases x : g t <;> cases y : f t <;> simp [eligible,x,y] at a ⊢
      split <;> split <;> simp_all

def lower (q : Case) (m : Move) := rest q m (fun t => priorDelivery q.mail t m)
def upperBox (q : Case) (m : Move) :=
  if q.inventory = .yes then q.mail else put q.mail m m.old m.date
def upper (q : Case) (m : Move) := rest q m (fun t => seen (upperBox q m) t m)

theorem limits {q m} (h : Facts q m) :
    (∀ v, Possible q v → lower q m ≤ v.amount ∧ v.amount ≤ upper q m) ∧
    (∃ v, Possible q v ∧ v.amount = lower q m) ∧
    (∃ v, Possible q v ∧ v.amount = upper q m) := by
  have ok : Completion q m (upperBox q m) := by
    unfold upperBox; split
    · exact Original.first h.2.2.1
    next op => exact put_ok h op (by simp [Moment.through]) _
  refine ⟨?_,?_,?_⟩
  · intro v i
    obtain ⟨b,p,k⟩ := version_at h i
    rw [amount_eq h k]
    refine ⟨rest_mono _ _ _ _ (fun t g => (k.2.1 t m).1 ((inherited k.1 t).2 g)),
      rest_mono _ _ _ _ ?_⟩
    intro t a
    have z := (k.2.1 t m).2 a
    unfold upperBox
    split
    · next full => rw [← k.1.2.2.2.2 full]; exact z
    obtain ⟨l,_,c,d,_,w,u⟩ := (notified ..).mp z
    rw [(put_seen _ _ _ _ _ (.inl rfl) (by simp [Moment.through])).1,Bool.or_eq_true]
    left
    have s := c.2.2.2.2.2.2
    simp only [Moment.through_iff] at s w u ⊢
    omega
  · let p := fun t => sample q.mail t none
    obtain ⟨v,k,i⟩ := exists_version h (Original.first h.2.2.1)
      (show Consistent q.mail p from fun _ => trialAllowed _ _ _)
    refine ⟨v,(versions_iff ..).mp i,?_⟩
    rw [amount_eq h k,lower]
    have j : (fun t => seen (p t) t m) = (fun t => priorDelivery q.mail t m) := by
      funext t; rw [Bool.eq_iff_iff]; simp [p,inSample]
    rw [j]
  · obtain ⟨v,k,i⟩ := exists_version h ok (constant _)
    exact ⟨v,(versions_iff ..).mp i,amount_eq h k⟩

theorem live_iff {q m} (h : Facts q m) : Alive q ↔ 0 < lower q m := by
  obtain ⟨all,⟨v,i,e⟩,_⟩ := limits h
  exact ⟨fun a => e ▸ a v i,fun k v i => Nat.lt_of_lt_of_le k (all v i).1⟩

theorem zero_iff {q m} (h : Facts q m) : PaidOff q ↔ upper q m = 0 := by
  obtain ⟨all,_,v,i,e⟩ := limits h
  exact ⟨fun a => e.symm.trans (a v i),fun k v i => Nat.eq_zero_of_le_zero
    (Nat.le_trans (all v i).2 (Nat.le_of_eq k))⟩

theorem exact_iff {q m} (h : Facts q m) (n : Nat) :
    common q Version.amount = some n ↔ lower q m = n ∧ upper q m = n := by
  obtain ⟨all,⟨u,i,e⟩,v,j,w⟩ := limits h
  rw [common_iff,and_iff_right (show ∃ m, Facts q m from ⟨m,h⟩)]
  constructor
  · intro a; exact ⟨e.symm.trans (a u i),w.symm.trans (a v j)⟩
  rintro ⟨l,r⟩ z k
  obtain ⟨lo,hi⟩ := all z k
  omega



theorem closed_iff {q m} (h : Facts q m) (yes : q.inventory = .yes) (d) :
    read q = some d ↔
      (PaidOff q ∧ d = response q m .settled) ∨
      (Alive q ∧ d = response q m (decideProof q.mail m q.date 1 .yes)) := by
  have pos {b p v} (k : OnCourse q m b p v) (l : 0 < v.amount) :
      v.reply = response q m (decideProof q.mail m q.date 1 .yes) := by
    rw [(fields h k).1,k.1.2.2.2.2 yes]
    simp [decideProof,Nat.ne_of_gt l]
  constructor
  · intro a
    have orig := a
    rw [read,(check_iff ..).mpr h,if_pos (show (some m).isSome = true from rfl),common_iff] at a
    by_cases x : Alive q
    · obtain ⟨v,k,i⟩ := exists_version h (Original.first h.2.2.1) (constant _)
      have j := (versions_iff ..).mp i
      exact .inr ⟨x,(a.2 v j).symm.trans (pos k (x v j))⟩
    rw [live_iff h] at x
    obtain ⟨v,i,e⟩ := (limits h).2.1
    obtain ⟨b,p,k⟩ := version_at h i
    have z : v.amount = 0 := by omega
    have w := (a.2 v i).symm.trans (fields h k).1
    rw [decideProof,if_pos z] at w
    exact .inl ⟨(settled_iff h).mp (orig.trans (congrArg some w)),w⟩
  rintro (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact (settled_iff h).mpr j
  rw [read,(check_iff ..).mpr h,if_pos (show (some m).isSome = true from rfl),common_iff]
  refine ⟨⟨m,h⟩,?_⟩
  intro v i
  obtain ⟨_,_,k⟩ := version_at h i
  exact pos k (j v i)


def decideCase (q : Case) : Option Common.Reply :=
  match check q with
  | none => Original.read q
  | some m =>
    if upper q m = 0 then some (response q m .settled)
    else if lower q m = 0 then none
    else if q.inventory = .yes then some (response q m (decideProof q.mail m q.date 1 .yes))
    else if Demand.old q.mail q.date m then some (response q m (.decided false (some .excluded)))
    else none

theorem refusal {q m} (h : Facts q m) :
    read q = none ↔ 0 < upper q m ∧
      (lower q m = 0 ∨ (q.inventory ≠ .yes ∧ ¬Demand.OldLetter q.mail q.date m)) := by
  have zero := zero_iff h
  have live := live_iff h
  constructor
  · intro r
    refine ⟨Nat.pos_of_ne_zero (fun z => by
      have y := (settled_iff h).mpr (zero.mpr z); rw [r] at y; contradiction),?_⟩
    by_cases l : lower q m = 0
    · exact .inl l
    have a := live.mpr (Nat.pos_of_ne_zero l)
    right
    constructor
    · intro yes
      have y := (closed_iff h yes _).mpr (.inr ⟨a,rfl⟩); rw [r] at y; contradiction
    intro e
    have y := (excluded_iff h).mpr ⟨a,e⟩; rw [r] at y; contradiction
  rintro ⟨u,k⟩
  cases e : read q with
  | none => rfl
  | some d =>
    have z : ¬ PaidOff q := fun a => (Nat.ne_of_gt u) (zero.mp a)
    by_cases yes : q.inventory = .yes
    · have a := ((closed_iff h yes d).mp e).resolve_left (fun w => z w.1)
      have l := live.mp a.1
      exact (Nat.ne_of_gt l (k.resolve_right (fun w => w.1 yes))).elim
    have a := ((open_iff h yes d).mp e).resolve_left (fun w => z w.1)
    exact ((k.resolve_left (Nat.ne_of_gt (live.mp a.1))).2 a.2.1).elim

theorem decideCase_eq (q) : decideCase q = read q := by
  cases e : check q with
  | none => simp [decideCase,read,e]
  | some m =>
    have h := (check_iff ..).mp e
    simp only [decideCase,e]
    split
    · next z => exact ((settled_iff h).mpr ((zero_iff h).mpr z)).symm
    next u =>
      have pos := Nat.pos_of_ne_zero u
      split
      · next z => exact ((refusal h).mpr ⟨pos,.inl z⟩).symm
      next l =>
        have a := (live_iff h).mpr (Nat.pos_of_ne_zero l)
        split
        · next yes => exact ((closed_iff h yes _).mpr (.inr ⟨a,rfl⟩)).symm
        next op =>
          split
          · next o => exact ((excluded_iff h).mpr ⟨a,(Demand.old_iff ..).mp o⟩).symm
          next o => exact ((refusal h).mpr
            ⟨pos,.inr ⟨op,mt (Demand.old_iff ..).mpr o⟩⟩).symm

structure One (x : Passing) (f : Post) (t : Moment) (y : Item Delivery) : Prop where
  full : Full x.r x.m x.cause x.permission
  different : x.m.id ≠ y.uid
  follows : x.m.date.earlier y.time = true
  within : y.time.through t = true
  direct : Qualifies x.r.b y
  inventory : f.inventory ≠ .conflict
  dates : ConsistentDates f.box x.m t



def checkOne (x : Passing) (f : Post) (t : Moment) (y : Item Delivery) :=
  (transfer (beginAt x.r) x.m x.cause x.permission).isSome &&
    Fiction.dated x.r x.m y && y.time.through t && f.inventory != .conflict &&
    sequenceOK f.box x.m t

theorem checkOne_iff (x f t y) : checkOne x f t y = true ↔ One x f t y := by
  simp only [checkOne,Fiction.dated,Bool.and_eq_true,full_iff,direct_iff,bne_iff_ne,sequence_iff]
  refine ⟨?_,fun k => ⟨⟨⟨⟨k.full,⟨⟨k.different,k.follows⟩,k.direct⟩⟩,k.within⟩,k.inventory⟩,k.dates⟩⟩
  rintro ⟨⟨⟨⟨a,⟨⟨b,c⟩,d⟩⟩,e⟩,g⟩,w⟩
  exact ⟨a,b,c,e,d,g,w⟩

theorem one {x f t y} (k : One x f t y) : Facts (file x f t [y]) x.m := by
  have a := k.follows
  have w := k.within
  have u : x.m.date.through t = true := by
    simp only [Moment.through_iff,Moment.before_iff] at a w ⊢; omega
  apply (check_iff ..).mp
  simp [check,checkRows,file,atDate,start,row,Trace.ordered,u,w,a,payments,k.direct.1,
    full_iff,k.full,sequence_iff,k.dates,bne_iff_ne,k.inventory,k.different]

theorem single_bounds {x f t y} (k : One x f t y) :
    lower (file x f t [y]) x.m =
      (if priorDelivery f.box y.time x.m then x.r.b.units else x.r.b.units - y.what.units) ∧
    upper (file x f t [y]) x.m =
      (if f.inventory = .yes ∧ seen f.box y.time x.m = false
       then x.r.b.units - y.what.units else x.r.b.units) := by
  have h := one k
  have d : x.m.date.through t = true := (active h).1
  have who : y.what.recipient ≠ x.m.next := by
    rw [← k.direct.2.2.1.2.1,show x.r.b.creditor = x.m.old from (active h).2.1.2.2.2.1]
    exact (active h).2.1.2.2.2.2.1
  have eq (g) : rest (file x f t [y]) x.m g =
      (if g y.time then x.r.b.units else x.r.b.units - y.what.units) := by
    cases a : g y.time <;>
      simp [rest,total,file,atDate,start,row,k.within,d,eligible,a,
        wrong_recipient {x.r.b with creditor:=x.m.next} y who,(direct_iff ..).mpr k.direct]
  refine ⟨eq _,?_⟩
  rw [upper,eq,upperBox]
  change (if seen (if f.inventory = .yes then f.box else put f.box x.m x.m.old x.m.date)
      y.time x.m then _ else _) = _
  by_cases j : f.inventory = .yes
  · cases a : seen f.box y.time x.m <;> simp [a,j]
  rw [if_neg j,(put_seen _ _ _ _ _ (.inl rfl) (by simp [Moment.through])).1]
  simp [j,Moment.through,k.follows]

theorem full_payment {x f t y} (k : One x f t y) (all : x.r.b.units ≤ y.what.units) :
    let q := file x f t [y]
    (common q Version.amount = some x.r.b.units ↔ NoticeRisk.Prior x.m y.time f) ∧
    (read q = some (response q x.m (.decided false (some .excluded))) ↔
      NoticeRisk.Prior x.m y.time f ∧ Demand.OldLetter f.box t x.m) ∧
    (read q = some (response q x.m .settled) ↔
      f.inventory = .yes ∧ NoticeRisk.SilentAt x.m y.time f) ∧
    (read q = none ↔ (f.inventory ≠ .yes ∨ seen f.box y.time x.m = true) ∧
      (¬NoticeRisk.Prior x.m y.time f ∨
        (f.inventory ≠ .yes ∧ ¬Demand.OldLetter f.box t x.m))) := by
  dsimp only
  have h := one k
  have pos : 0 < x.r.b.units := (active h).2.2
  obtain ⟨l,u⟩ := single_bounds k
  rw [exact_iff h,excluded_iff h,live_iff h,settled_iff h,zero_iff h,refusal h,l,u,
    NoticeRisk.prior_iff,NoticeRisk.silent_iff,Nat.sub_eq_zero_of_le all]
  have m := Outcomes.itself f.box y.time x.m
  by_cases c : f.inventory = .yes <;> cases a : seen f.box y.time x.m <;>
    cases b : priorDelivery f.box y.time x.m <;>
    simp [file,c,a,b,pos,Nat.ne_of_gt pos,Ne.symm (Nat.ne_of_gt pos)] at m ⊢

end Dogma.Cession.Mail.WithoutLetter.Common.FormerFull
