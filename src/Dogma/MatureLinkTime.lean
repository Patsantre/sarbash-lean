import Dogma.MatureLinkInput

set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Offset.Register.Audit.Catalog.MatureLink
open Linked



theorem matureChecks (v : Hearing.Policy) (f : Hearing.File) (c e)
    (mode : v.view.early = .whenReceived)
    (m : Mature (initial v (stamped f c e) e.time) f.d.passive.term) (x : Bool) :
    Detail.checks v (stamped {f with canPrepay := x} c e) e.time =
    Detail.checks v (stamped f c e) e.time := by
  have h := (due_iff ..).mpr m
  simp only [initial,mode,if_true,stamped,changeNotice] at h
  cases a : v.mature <;>
    simp only [Detail.checks,Detail.dates,stamped,changeNotice,Hearing.point,
      operative,mode,if_true,if_false,Hearing.adjusted,a,Detail.timing,ready,h,
      Bool.or_true,Bool.true_or] <;> rfl

theorem matureStep (p : Policy) (s e c who) (f : Hearing.File)
    (mode : p.law.view.early = .whenReceived)
    (m : Mature (initial p.law (stamped f c e) e.time) f.d.passive.term) (x : Bool) :
    decideAct p s e c who {f with canPrepay := x} = decideAct p s e c who f ∧
    refusal p s e c {f with canPrepay := x} = refusal p s e c f ∧
    Detail.describe p s e c {f with canPrepay := x} = Detail.describe p s e c f := by
  have ck := matureChecks _ _ _ _ mode m x
  have v : Hearing.verdict p.law (stamped {f with canPrepay := x} c e) e.time =
      Hearing.verdict p.law (stamped f c e) e.time := by
    rw [Detail.verdict_iff,Detail.verdict_iff,ck]; rfl
  refine ⟨?_,?_,?_⟩
  · unfold stamped at v
    simp only [decideAct,v]
  · simp only [refusal,v]; rfl
  · simp only [Detail.describe,Detail.found,ck,v]; rfl


theorem matureAct (p : Policy) (s e c who) (f : Hearing.File)
    (mode : p.law.view.early = .whenReceived)
    (m : Mature (initial p.law (stamped f c e) e.time) f.d.passive.term) (x y) :
    decideAct p s e c who (toggle f x) = decideAct p s e c who (toggle f y) ∧
    Detail.describe p s e c (toggle f x) = Detail.describe p s e c (toggle f y) := by
  have ck : Detail.checks p.law (stamped (toggle f x) c e) e.time =
      Detail.checks p.law (stamped (toggle f y) c e) e.time := by
    have h := (due_iff ..).mpr m
    simp only [initial,mode,if_true,stamped,changeNotice] at h
    cases a : p.law.mature <;>
      simp only [Detail.checks,Detail.dates,toggle,stamped,changeNotice,Hearing.point,
        operative,mode,if_true,if_false,Hearing.adjusted,a,Detail.timing,ready,h,Bool.or_true] <;> rfl
  have v : Hearing.verdict p.law (stamped (toggle f x) c e) e.time =
      Hearing.verdict p.law (stamped (toggle f y) c e) e.time := by
    rw [Detail.verdict_iff,Detail.verdict_iff,ck]; rfl
  constructor
  · unfold stamped at v
    simp only [decideAct,v]; rfl
  simp only [Detail.describe,Detail.found,ck,v]; rfl



def SameStep (d : Key → Option Original) (r t : Registry) (p : Policy) (e : Event) :=
  ∀ y, row (.grounded d) t p y e = row (.grounded d) r p y e ∧
    Detail.cause (.grounded d) t p y e = Detail.cause (.grounded d) r p y e

theorem sameStep (d r t p e)
    (rights : t.rights = r.rights) (born : t.born = r.born) (copies : t.copies = r.copies)
    (files : ∀ k who c, e.what = .delivery k who → r.copies k = some c →
      t.acts c.act = r.acts c.act ∨
      ∃ f x, r.acts c.act = some f ∧ t.acts c.act = some {f with canPrepay := x} ∧
        p.law.view.early = .whenReceived ∧
        Mature (initial p.law (stamped f c e) e.time) f.d.passive.term) :
    SameStep d r t p e := by
  intro y
  have recEq : recorded t = recorded r := by funext a b; simp only [recorded,rights,born]
  have safeEq : safe t y = safe r y := by
    funext a; cases a <;> simp only [safe,within,rights]
  cases msg : e.what with
  | payment =>
    constructor
    · have h : decideRow t p y e = decideRow r p y e := by
        simp only [decideRow,inspect,msg,cash,rights,born,recEq,reason,safeEq]
      have ex (a) : explain t p y e a = explain r p y e a := by simp [explain,msg]
      simp only [row,attached,msg,h,ex]
    simp [Detail.cause,msg]
  | delivery k who =>
    cases cp : r.copies k with
    | none => simp [row,attached,msg,copies,cp,Detail.cause]
    | some c =>
      have finish (att : attached (.grounded d) t e = attached (.grounded d) r e)
          (dec : decideRow t p y e = decideRow r p y e)
          (ex : ∀ a, explain t p y e a = explain r p y e a) :
          row (.grounded d) t p y e = row (.grounded d) r p y e := by
        simp only [row,att,dec,ex]
      rcases files k who c msg cp with eq|⟨f,x,a,b,mode,m⟩
      · have att : attached (.grounded d) t e = attached (.grounded d) r e := by
          simp only [attached,msg,copies,cp,eq]
        refine ⟨finish att ?_ ?_,?_⟩
        · simp [decideRow,inspect,delivered,msg,copies,cp,eq,recEq,safeEq,reason]
        · intro l; cases l <;> simp [explain,msg,copies,cp,eq]
        simp [Detail.cause,msg,copies,cp,eq,att,recEq]
      obtain ⟨dec,why,desc⟩ := matureStep p y e c who f mode m x
      have att : attached (.grounded d) t e = attached (.grounded d) r e := by
        simp only [attached,msg,copies,cp,a,b]; rfl
      have h : inspect t p y e = inspect r p y e := by
        simp [inspect,delivered,msg,copies,cp,a,b,recEq,dec]
      have g : reason t e = reason r e := by
        simp only [reason,msg,copies,cp,a,b,recEq]; rfl
      refine ⟨finish att (by simp only [decideRow,h,g,safeEq]) ?_,?_⟩
      · intro l; cases l <;> simp [explain,msg,copies,cp,a,b,why]
      simp [Detail.cause,msg,copies,cp,a,b,att,recEq,desc]
      rfl

theorem sameWalk (d r t p es) (steps : ∀ e ∈ es, SameStep d r t p e) (y) :
    advance (.grounded d) t p y es = advance (.grounded d) r p y es ∧
    Detail.explainRows (.grounded d) t p y es = Detail.explainRows (.grounded d) r p y es := by
  induction es generalizing y with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp steps
    obtain ⟨h,c⟩ := head y
    cases u : row (.grounded d) r p y e with
    | error => simp only [advance,Detail.explainRows,h,c,u,and_self]
    | ok l =>
      obtain ⟨g,b⟩ := ih tail (apply y l.action)
      simp only [advance,Detail.explainRows,h,c,u,g,b,and_self]

def AtTerm (j : Journal) (b : Bond) := ∀ e ∈ slice j, ∀ k who c f,
  e.what = .delivery k who → j.src.copies k = some c → j.src.acts c.act = some f →
  f.d.passive.b = b → j.policy.law.view.early = .whenReceived ∧
    Mature (initial j.policy.law (stamped f c e) e.time) f.d.passive.term

theorem omitted_iff (j b) (u : (query j.src.entries (id b)).bind Entry.setting = none) :
    b ∉ questions j ↔ AtTerm j b := by
  rw [question_iff]
  constructor
  · intro h e em k who c f msg cp fd same
    have n : skip j.policy e f = true := by
      cases m : skip j.policy e f with
      | true => rfl
      | false =>
        exact False.elim (h ⟨e,em,k,who,c,f,msg,cp,fd,same,u,by rw [← skip_iff,m]; simp⟩)
    exact (skip_iff ..).mp n
  rintro h ⟨e,em,k,who,c,f,msg,cp,fd,same,_,late⟩
  exact late (h e em k who c f msg cp fd same)

theorem map_put (s b x i) : find (fill s b x).entries i = (find s.entries i).map (put b x) := by
  have h : supply [(b,x)] = put b x := by
    funext r
    by_cases e : r.right.b = b <;> simp [supply,pick,put,e]
  rw [← h]
  simpa only [h,fill] using find_map [(b,x)] s.entries i

theorem stat (s b x) : (basis (fill s b x)).statute = (basis s).statute := by
  funext i
  simp only [basis,grounds,map_put]
  cases find s.entries i with
  | none => rfl
  | some r => simp [(put_title b x r).2.2.1]

theorem sameCommon (s b x) : common (fill s b x).entries (fill s b x).bar =
    common s.entries s.bar := by
  have h : (fun i => ((find (fill s b x).entries i).map Entry.kind).getD .other) =
      (fun i => ((find s.entries i).map Entry.kind).getD .other) := by
    funext i
    rw [map_put]
    cases find s.entries i with
    | none => rfl
    | some r => simp [(put_title b x r).2.2.2]
  simp only [common,h]; rfl

theorem sameDocs (s b x) : docs (fill s b x) = docs s := by
  funext k
  rw [docs,docs,verify_fill]
  cases cp : s.copies k with
  | none => simp [fill,cp]
  | some c =>
    cases a : s.acts c.act with
    | none => simp [fill,cp,a]
    | some f =>
      cases h : quiet b f <;> simp [fill,cp,a,mark,h] <;> rfl

theorem sameCopies (s b x) : (register (fill s b x)).copies = (register s).copies := by
  funext k
  cases cp : s.copies k with
  | none => simp [register,fill,cp]
  | some c =>
    cases a : s.acts c.act with
    | none => simp [register,fill,cp,a]
    | some f => cases h : quiet b f <;> simp [register,fill,cp,a,mark,h] <;> rfl

theorem sameRights (s b x v w) :
    (book (fill s b x) v w).rights = (book s v w).rights ∧
    (book (fill s b x) v w).born = (book s v w).born := by
  constructor <;> funext i <;>
    simp only [book,Ban.registry,Dates.Roles.register,register,map_put,
      Dates.Roles.Title.asActive,Dates.Grounds.special,stat] <;>
    cases find s.entries i with
    | none => rfl
    | some r =>
      simp only [Option.map,(put_title b x r).1,(put_title b x r).2.1]

def encoded (s : Source) (v : Veto.Social) (w : World) (f : Hearing.File) :=
  let g := Dates.Roles.encode (basis s) (caseFile f)
  Veto.qualify v (Ban.terms (common s.entries s.bar) g) g w

theorem act_at (s v w i f) (a : s.acts i = some f) :
    (book s v w).acts i = if checked f then some (encoded s v w f) else none := by
  cases h : checked f <;> simp [book,Ban.registry,Dates.Roles.register,register,a,h,encoded]

theorem encoded_fill (s b x v w f) :
    encoded (fill s b x) v w (mark b x f) =
      if quiet b f then {encoded s v w f with canPrepay := x} else encoded s v w f := by
  simp only [encoded,sameCommon,Dates.Roles.encode,Dates.Roles.Title.asActive,
    Dates.Grounds.special,stat]
  cases h : quiet b f <;> simp only [mark,h,if_true,Bool.false_eq_true,if_false] <;> rfl

theorem step_at (j b x w) (onTime : AtTerm j b) (e) (m : e ∈ slice j) :
    SameStep (docs j.src) (book j.src j.social w) (book (fill j.src b x) j.social w)
      (Dates.Roles.runPolicy j.policy) (action e) := by
  obtain ⟨r,t⟩ := sameRights j.src b x j.social w
  apply sameStep _ _ _ _ _ r t (sameCopies ..)
  intro k who z msg cp
  have u := (delivery ..).mp msg
  change (register j.src).copies k = some z at cp
  cases copy : j.src.copies k with
  | none => simp [register,copy] at cp
  | some c =>
    cases a : j.src.acts c.act with
    | none => simp [register,copy,a] at cp
    | some f =>
      simp [register,copy,a] at cp
      subst z
      have ay : (fill j.src b x).acts c.act = some (mark b x f) := by simp [fill,a]
      have chk : checked (mark b x f) = checked f := by unfold mark; split <;> rfl
      simp only [copyOf,act_at _ _ _ _ _ a,act_at _ _ _ _ _ ay,chk,encoded_fill]
      cases checked f with
      | false => exact .inl rfl
      | true =>
        cases h : quiet b f with
        | false => exact .inl rfl
        | true =>
          obtain ⟨mode,dueAt⟩ := onTime e m k who c f u copy a ((of_decide_eq_true h).1)
          refine .inr ⟨encoded j.src j.social w f,x,rfl,rfl,mode,?_⟩
          rw [(eventTime e).2.1]
          exact dueAt

theorem sameAudit (j b x w) (onTime : AtTerm j b) :
    Detail.audit (.grounded (docs (fill j.src b x))) (book (fill j.src b x) j.social w)
      (Dates.Roles.runPolicy j.policy) (j.tape.map action) j.date =
    Detail.audit (.grounded (docs j.src)) (book j.src j.social w)
      (Dates.Roles.runPolicy j.policy) (j.tape.map action) j.date := by
  have st : ∀ e ∈ (slice j).map action,
      SameStep (docs j.src) (book j.src j.social w) (book (fill j.src b x) j.social w)
        (Dates.Roles.runPolicy j.policy) e := by
    intro e h
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp h
    exact step_at _ _ _ _ onTime u m
  obtain ⟨a,g⟩ := sameWalk _ _ _ _ _ st {}
  simp only [Detail.audit,explainAll,cut,sameDocs]
  unfold slice at a g
  rw [a,g]

theorem samePosition (s b x z d i) :
    position (fill s b x) z d i = position s z d i := by
  simp only [position,lookup]
  cases query s.entries i with
  | none => rfl
  | some r =>
    simp only [Option.map,chronology,(put_title b x r).1,(put_title b x r).2.1]


def OpenField (j : Journal) (b : Bond) :=
  (∃ r, query j.src.entries (id b) = some r ∧ r.right.b = b ∧ r.setting = none) ∧
  ∀ e ∈ slice j, ∀ k who c f, e.what = .delivery k who →
    j.src.copies k = some c → j.src.acts c.act = some f →
    id f.d.passive.b = id b → quiet b f = true

theorem openField (j b) (sup : Supported j) (mem : ∃ f ∈ holes j, f.d.passive.b = b) :
    OpenField j b := by
  obtain ⟨g,h,rfl⟩ := mem
  obtain ⟨r,q,s,t⟩ := (sup g h).1
  refine ⟨⟨r,q,s,t⟩,?_⟩
  intro e m k who c f msg cp fd eq
  have u : (query j.src.entries (id f.d.passive.b)).bind Entry.setting = none := by
    simp [eq,q,t]
  obtain ⟨⟨r',q',s',_⟩,y⟩ := sup f ((holes_iff ..).mpr ⟨e,m,⟨k,who,c,msg,cp,fd⟩,u⟩)
  rw [eq,q] at q'
  cases Option.some.inj q'
  exact decide_eq_true ⟨s'.symm.trans s,y⟩

theorem otherSetting (s b x i) (h : i ≠ id b) :
    query (fill s b x).entries i = query s.entries i := by
  rw [lookup]
  cases q : query s.entries i with
  | none => rfl
  | some u =>
    have ne : u.right.b ≠ b := by
      intro e
      exact h (((distinct (id u.right.b) i).mp (found _ _ _ q).2).symm.trans (congrArg id e))
    simp [put,ne]

theorem sameFaults (j b x f) (field : OpenField j b)
    (aligned : id f.d.passive.b = id b → quiet b f = true) :
    Dates.faults (basis (fill j.src b x)) (caseFile (mark b x f)) =
    Dates.faults (basis j.src) (caseFile f) := by
  have special : (basis (fill j.src b x)).special = (basis j.src).special := by
    funext a l; simp only [Dates.Grounds.special,stat]
  by_cases h : id f.d.passive.b = id b
  · have q := aligned h
    obtain ⟨eq,off,off'⟩ := of_decide_eq_true q
    obtain ⟨r,hit,key,u⟩ := field.1
    have old : (basis j.src).setting (serial f.d.passive.b) = none := by
      change ((query j.src.entries (id f.d.passive.b)).bind Entry.setting).map setting = none
      simp [h,hit,u]
    have new : (basis (fill j.src b x)).setting (serial f.d.passive.b) =
        some (setting (clause b x)) := by
      change ((query (fill j.src b x).entries (id f.d.passive.b)).bind Entry.setting).map setting = _
      simp [lookup,h,hit,key,u,put]
    have right : Early.right (basis (fill j.src b x)).trade .illustration (setting (clause b x)) =
        if x then .yes else .no := (allowed ..).trans (clause_right ..)
    have claim : (setting (clause b x)).claim = bond f.d.passive.b := by rw [eq]; rfl
    have d : (basis j.src).defer = true := rfl
    simp only [mark,q,if_true,Dates.faults,special,caseFile,toggle,encode,bond] at *
    cases x <;> simp [new,old,right,claim,d,off,off']
  have nq : quiet b f ≠ true := fun v => h (congrArg id (of_decide_eq_true v).1)
  have same : (basis (fill j.src b x)).setting (caseFile f).d.passive.b.key =
      (basis j.src).setting (caseFile f).d.passive.b.key :=
    congrArg (fun r : Option Entry => (r.bind Entry.setting).map setting) (otherSetting _ _ x _ h)
  simp only [mark,if_neg nq,Dates.faults,special,same]
  rfl

theorem sameCheck (j b x) (field : OpenField j b) (e) (m : e ∈ slice j) :
    Dates.check (basis (fill j.src b x))
      (Dates.Roles.papers (basis (fill j.src b x)) (register (fill j.src b x))) (action e) =
    Dates.check (basis j.src) (Dates.Roles.papers (basis j.src) (register j.src)) (action e) := by
  simp only [Dates.check,Dates.Roles.papers,Dates.Roles.register,sameCopies]
  cases msg : e.what with
  | payment => simp [action,msg]
  | delivery k who =>
    rw [(delivery ..).mpr msg]
    cases cp : j.src.copies k with
    | none => simp [register,cp]
    | some c =>
      cases fd : j.src.acts c.act with
      | none => simp [register,cp,fd]
      | some f =>
        have h := sameFaults j b x f field (field.2 e m k who c f msg cp fd)
        have chk : checked (mark b x f) = checked f := by unfold mark; split <;> rfl
        have signEq : ((caseFile (mark b x f)).canPrepay =
            (caseFile (mark b x f)).d.passive.permittedEarly) ↔
            (caseFile f).canPrepay = (caseFile f).d.passive.permittedEarly := by
          unfold mark; split
          · rename_i good
            obtain ⟨_,l,r⟩ := of_decide_eq_true good
            exact ⟨fun _ => l.trans r.symm,fun _ => rfl⟩
          rfl
        have a : (fill j.src b x).acts c.act = some (mark b x f) := by simp [fill,fd]
        cases ok : checked f <;> simp [register,cp,fd,a,chk,ok,copyOf,Dates.reported,h,signEq]

theorem samePast (j b x w) (onTime : AtTerm j b) (e) :
    History.past (fill j.src b x) j.policy j.social w (slice j) e =
    History.past j.src j.policy j.social w (slice j) e := by
  rw [History.past,History.past,sameDocs]
  apply (sameWalk _ _ _ _ _ _ _).1
  intro a h
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp h
  exact step_at _ _ _ _ onTime u (List.mem_filter.mp m).1

theorem samePossible (j b x w) (onTime : AtTerm j b) (e) (m : e ∈ slice j) (c f) :
    History.possible (fill j.src b x) j.policy j.social w (slice j) e c f =
    History.possible j.src j.policy j.social w (slice j) e c f := by
  simp only [History.possible,History.live,samePast _ _ _ _ onTime,sameDocs,sameCommon,
    (step_at j b x w onTime e m _).2]

theorem sameFlags (j b x) (onTime : AtTerm j b) (field : OpenField j b)
    (e) (m : e ∈ slice j) :
    Catalog.sufficient (fill j.src b x) j.policy e = Catalog.sufficient j.src j.policy e ∧
    History.sufficient (fill j.src b x) j.policy j.social (slice j) e =
      History.sufficient j.src j.policy j.social (slice j) e := by
  have outside (n : ∀ k who c f, e.what = .delivery k who → j.src.copies k = some c →
      j.src.acts c.act = some f → id f.d.passive.b ≠ id b) :
      Catalog.sufficient (fill j.src b x) j.policy e = Catalog.sufficient j.src j.policy e ∧
      History.sufficient (fill j.src b x) j.policy j.social (slice j) e =
        History.sufficient j.src j.policy j.social (slice j) e := by
    have copy : (fill j.src b x).copies = j.src.copies := rfl
    have worlds : History.worlds (fill j.src b x) = History.worlds j.src := rfl
    simp only [History.sufficient,Maturity.sufficient,Maturity.bypass,
      Catalog.sufficient,History.dispense,copy,worlds,samePossible _ _ _ _ onTime _ m]
    cases msg : e.what with
    | payment => exact ⟨rfl,rfl⟩
    | delivery k who =>
      cases cp : j.src.copies k with
      | none => simp [Option.any,cp]
      | some c =>
        cases fd : j.src.acts c.act with
        | none =>
          have u : (fill j.src b x).acts c.act = none := by simp [fill,fd]
          simp [cp,fd,u,Option.any]
        | some f =>
          have ne := n k who c f msg cp fd
          have q : quiet b f ≠ true := fun h => ne (congrArg id (of_decide_eq_true h).1)
          have u : (fill j.src b x).acts c.act = some f := by simp [fill,fd,mark,q]
          have g : (basis (fill j.src b x)).setting (serial f.d.passive.b) =
              (basis j.src).setting (serial f.d.passive.b) :=
            congrArg (fun r : Option Entry => (r.bind Entry.setting).map setting)
              (otherSetting j.src _ x _ ne)
          simp [cp,fd,u,Option.any,g]
  by_cases h : ∃ k who c f, e.what = .delivery k who ∧ j.src.copies k = some c ∧
      j.src.acts c.act = some f ∧ id f.d.passive.b = id b
  · obtain ⟨k,who,c,f,msg,cp,fd,eq⟩ := h
    have q := field.2 e m k who c f msg cp fd eq
    have dueNow := (onTime e m k who c f msg cp fd (of_decide_eq_true q).1).2
    have l := (Catalog.sufficient_iff j.src j.policy _ _ _ _ _ msg cp fd).mpr
      (.inr (.inr (.inr dueNow)))
    have d : (fill j.src b x).acts c.act = some (toggle f x) := by simp [fill,fd,mark,q]
    have r := (Catalog.sufficient_iff (fill j.src b x) j.policy _ _ _ _ _ msg cp d).mpr
      (.inr (.inr (.inr dueNow)))
    simp [History.sufficient,Maturity.sufficient,l,r]
  exact outside fun k who c f msg cp fd eq => h ⟨k,who,c,f,msg,cp,fd,eq⟩




theorem matureHistory (j b x) (onTime : AtTerm j b) (field : OpenField j b) :
    History.review (fill j.src b x) j.policy j.social j.tape j.date =
    History.review j.src j.policy j.social j.tape j.date := by
  obtain ⟨cleanEq,problemsEq⟩ := Linked.sameChecks j (some (b,x))
  rw [source] at cleanEq problemsEq
  have flags := History.sameFlags _ _ (slice j) (fun e m => (sameFlags j b x onTime field e m).2)
  have omit := (History.sameFlags _ _ (slice j)
    (fun e m => (sameFlags j b x onTime field e m).1)).2
  have ds : Dates.discrepancies (basis (fill j.src b x))
      (Dates.Roles.papers (basis (fill j.src b x)) (register (fill j.src b x)))
      (through (j.tape.map action) j.date) =
      Dates.discrepancies (basis j.src) (Dates.Roles.papers (basis j.src) (register j.src))
        (through (j.tape.map action) j.date) := by
    rw [cut]
    unfold Dates.discrepancies List.bind
    apply congrArg List.join
    apply map_eq
    intro e h
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
    rw [sameCheck _ _ _ field a m]
  have vs : Ban.versions (.grounded (docs (fill j.src b x)))
        (Dates.Roles.register (basis (fill j.src b x)) (register (fill j.src b x)))
        (Dates.Roles.runPolicy j.policy) j.social
        (common (fill j.src b x).entries (fill j.src b x).bar) (j.tape.map action) j.date =
      Ban.versions (.grounded (docs j.src)) (Dates.Roles.register (basis j.src) (register j.src))
        (Dates.Roles.runPolicy j.policy) j.social (common j.src.entries j.src.bar)
        (j.tape.map action) j.date := by
    unfold Ban.versions
    apply map_eq
    intro w _
    exact congrArg (fun z => (w,z)) (sameAudit j b x w onTime)
  have h : hearing (fill j.src b x) j.policy j.social j.tape j.date =
      hearing j.src j.policy j.social j.tape j.date := by
    simp only [hearing,Dates.Roles.review,ds,vs]
    rfl
  unfold slice at flags omit
  simp only [History.review,Maturity.screen,Maturity.omitted,cleanEq,problemsEq,h,
    flags.1,flags.2,omit]

end Dogma.Offset.Register.Audit.Catalog.MatureLink
