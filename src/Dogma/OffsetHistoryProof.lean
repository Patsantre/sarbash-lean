import Dogma.OffsetHistoryReview
import Dogma.OffsetTwin

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace Dogma.Offset.Register.Audit.Catalog.History



theorem permits (s p v es d x z ds) :
    (∃ rows, review s p v es d = .ok rows ∧ (x, some (z,ds)) ∈ rows) ↔
      Maturity.Checked s es d ∧
      (∀ e ∈ through es d, sufficient s p v es e = true) ∧
      Dates.Roles.Valid (basis s) (register s) (common s.entries s.bar) (es.map action) d ∧
      x ∈ worlds s ∧
      Retains (.grounded (docs s)) (book s v x) (Dates.Roles.runPolicy p) {}
        ((through es d).map action) z ∧
      ds = Maturity.explain (Maturity.omitted s p es d) (Detail.explainRows (.grounded (docs s))
        (book s v x) (Dates.Roles.runPolicy p) {} ((through es d).map action)) := by
  have eq : (through es d).all (sufficient s p v (through es d)) =
      (through es d).all (sufficient s p v es) :=
    (sameFlags _ _ _ (fun e m => atCut s p v es d e (List.mem_filter.mp m).2)).1
  have each := Dates.Roles.permits (basis s) (.grounded (docs s)) (register s) p v
    (common s.entries s.bar) (es.map action) d x z
  rw [← cut, worlds_iff]
  constructor
  · rintro ⟨rows,ok,mem⟩
    obtain ⟨checked,all,rs,source,rfl⟩ := (accepted ..).mp ok
    obtain ⟨notes,hit,rfl⟩ := (Maturity.displayed ..).mp mem
    obtain ⟨facts,a,b,path,rfl⟩ := (each notes).mp ⟨rs,source,hit⟩
    exact ⟨checked,List.all_eq_true.mp (eq.symm.trans all),facts,⟨a,b⟩,path,rfl⟩
  rintro ⟨checked,all,facts,⟨a,b⟩,path,rfl⟩
  obtain ⟨rs,source,mem⟩ := (each _).mpr ⟨facts,a,b,path,rfl⟩
  exact ⟨_,(accepted ..).mpr ⟨checked,eq.trans (List.all_eq_true.mpr all),rs,source,rfl⟩,
    (Maturity.displayed ..).mpr ⟨_,mem,rfl⟩⟩

theorem populated (s p v es d rows) (ok : review s p v es d = .ok rows) :
    (∃ x z ds, (x,some (z,ds)) ∈ rows) ∧ ∀ x, (x,none) ∉ rows := by
  obtain ⟨_,_,rs,h,rfl⟩ := (accepted ..).mp ok
  obtain ⟨⟨x,z,ds,mem⟩,all⟩ := Dates.Roles.populated _ _ _ _ _ _ _ _ _ h
  refine ⟨⟨x,z,_,(Maturity.displayed ..).mpr ⟨ds,mem,rfl⟩⟩,?_⟩
  intro y hit
  obtain ⟨⟨u,b⟩,m,eq⟩ := List.mem_map.mp hit
  cases b with
  | none => exact all u m
  | some _ => simp at eq



theorem net_iff (s p v es d rows) (ok : review s p v es d = .ok rows)
    (x z e l y i a b n) (em : e ∈ through es d) (pos : AtRow s p v x es d z e l y) :
    l.action = .net i a b n ↔ Entitled s p v x e y i a b n := by
  obtain ⟨checked,_,_,src,_⟩ := (accepted ..).mp ok
  obtain ⟨inside,_,_,hit⟩ := Dates.Roles.belongs _ _ _ _ _ _ _ _ _ pos
  have fit := ((Dates.Roles.accepted ..).mp src).1.2.1 _ inside
  have inspected := ((okRow ..).mp ((row_iff ..).mp hit).2.1).1
  have cross : l.action = .net i a b n ↔ Dates.Roles.Claimed (basis s) (register s)
      p v (common s.entries s.bar) x y (action e) i a b n := by
    rw [← Dates.Roles.inspect_iff _ _ _ _ _ _ _ _ _ _ _ _ fit, ← Option.some.injEq, ← inspected]
    rfl
  rw [cross]
  constructor
  · rintro ⟨k,u,copy,file,delivery',cp,fd,_,left,right,found⟩
    have msg := (delivery ..).mp delivery'
    obtain ⟨c,f,o,paper,act,good,_,txt,sh,original⟩ :=
      (authentic ..).mp (Maturity.paper _ _ _ checked _ em _ _ msg)
    simp [register,paper,act] at cp
    subst copy
    simp [register,copyOf,act,good] at fd
    subst file
    have ban := (Mandate.authority _ _ _ _ _ _ _ _ _ _ found).2.2.2.1
    simp only [stamped,Veto.qualify,Bool.or_eq_false_iff] at ban
    simp only [Veto.qualify,ban.2,Bool.or_false] at found
    obtain ⟨served,ref,ha,hb,positive,amount⟩ := found
    change i = c.act at ref
    subst i
    rw [(eventTime e).2.1] at positive
    obtain ⟨yes,adm⟩ := (permission p.law f c e good txt).mp positive
    rw [show action e = e by simp [action,msg]] at served
    exact ⟨k,u,c,f,o,msg,paper,rfl,act,good,txt,sh,original,ha,hb,
      ⟨served.1,txt,served.2.2⟩,left,right,ban.2,yes,adm,amount⟩
  rintro ⟨k,u,c,f,_,msg,paper,rfl,act,good,txt,_,_,rfl,rfl,served,left,right,ban,yes,adm,amount⟩
  have cp : (register s).copies k = some (copyOf f c) := by simp [register,paper,act]
  have fd : (register s).acts (copyOf f c).act = some (caseFile f) := by
    simp [register,copyOf,act,good]
  have ev := (delivery ..).mpr msg
  have fitNow := (fit _ _ _ _ ev cp fd).2 served.2.2.2.2.2.1
  refine ⟨k,u,_,_,ev,cp,fd,fitNow,left,right,?_⟩
  change Veto.reject _ _ (caseFile f).d.notice.what _ = false at ban
  simp only [Veto.qualify,ban,Bool.or_false]
  refine ⟨?_,rfl,rfl,rfl,?_,amount⟩
  · rw [show action e = e by simp [action,msg]]
    exact ⟨served.1,by simp [copyOf,caseFile,txt],served.2.2⟩
  rw [(eventTime e).2.1]
  exact (permission _ _ _ _ good txt).mpr ⟨yes,adm⟩



theorem completeAnswer (s p v es d rows) (ok : review s p v es d = .ok rows)
    (x z ds) (mem : (x,some (z,ds)) ∈ rows) (passed : z.failure = none)
    (e) (em : e ∈ through es d) :
    ∃ l ∈ z.lines, ∃ y, l.event = e.uid ∧ AtRow s p v x es d z e l y ∧
      (past s p v x es e).ledger = y ∧
      ∀ i a b n, l.action = .net i a b n ↔ Entitled s p v x e y i a b n := by
  obtain ⟨h,_,_,_,path,_⟩ := (permits ..).mp ⟨rows,ok,mem⟩
  simp only [Retains,passed] at path
  obtain ⟨l,y,r⟩ := walk path (action e) (List.mem_map_of_mem _ em)
  have pos : AtRow s p v x es d z e l y := by unfold AtRow; rw [cut]; exact r
  obtain ⟨_,lm,uid,_⟩ := Dates.Roles.belongs _ _ _ _ _ _ _ _ _ pos
  have ledger := (atPosition _ _ _ _ _ _ _ _ _ _ h.2.1 pos).2.1
  unfold past at ledger
  rw [prior_cut _ _ _ (List.mem_filter.mp em).2] at ledger
  exact ⟨l,lm,y,uid.symm.trans (eventTime e).1,pos,ledger,
    fun _ _ _ _ => net_iff _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ em pos⟩

theorem debit (s p v es d rows) (ok : review s p v es d = .ok rows)
    (x z e l y i a b n) (em : e ∈ through es d) (pos : AtRow s p v x es d z e l y)
    (net : l.action = .net i a b n) :
    ∃ k who c f, e.what = .delivery k who ∧ s.copies k = some c ∧ c.act = i ∧
      s.acts i = some f ∧ a = serial f.d.active.b ∧ b = serial f.d.passive.b ∧
      Dated s p e c f ∧ Comparison y i a b n ∧
      (apply y l.action).offset a = y.offset a + n ∧
      (apply y l.action).offset b = y.offset b + n ∧
      (∀ j, j ≠ a → j ≠ b → (apply y l.action).offset j = y.offset j) ∧
      room (apply y l.action) (encode f.d.active) + n = room y (encode f.d.active) ∧
      room (apply y l.action) (encode f.d.passive) + n = room y (encode f.d.passive) := by
  obtain ⟨_,_,_,src,_⟩ := (accepted ..).mp ok
  obtain ⟨inside,_,_,hit⟩ := Dates.Roles.belongs _ _ _ _ _ _ _ _ _ pos
  have fit := ((Dates.Roles.accepted ..).mp src).1.2.1 _ inside
  have real := (step_iff ..).mpr ((okRow ..).mp ((row_iff ..).mp hit).2.1)
  rw [net] at real
  obtain ⟨_,_,_,_,da,db,_,other⟩ := balanced real
  obtain ⟨k,u,c,f,_,msg,paper,rfl,act,good,txt,_,_,aa,bb,served,_,_,_,yes,adm,amount⟩ :=
    (net_iff _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ em pos).mp net
  have cp : (register s).copies k = some (copyOf f c) := by simp [register,paper,act]
  have fd : (register s).acts (copyOf f c).act = some (caseFile f) := by
    simp [register,copyOf,act,good]
  have sound := (fit _ _ _ _ ((delivery ..).mpr msg) cp fd).2 served.2.2.2.2.2.1
  have found : Mandate.Founded p y (action e) (copyOf f c) u (caseFile f) c.act a b n := by
    refine ⟨?_,rfl,aa,bb,?_,amount⟩
    · rw [show action e = e by simp [action,msg]]
      exact ⟨served.1,by simp [copyOf,caseFile,txt],served.2.2⟩
    rw [(eventTime e).2.1]
    exact (permission _ _ _ _ good txt).mpr ⟨yes,adm⟩
  have eff := Dates.Roles.impact _ _ _ _ _ _ _ _ _ _ _ sound found
  rw [net]
  exact ⟨k,u,c,f,msg,paper,rfl,act,aa,bb,dates _ _ _ _ _ _ _ _ _ _ sound eff bb,
    compareStep _ _ _ _ _ _ _ _ real,da,db,other,eff.2.2.2.2.1,eff.2.2.2.2.2.1⟩



theorem skipped (s p v es d rows) (ok : review s p v es d = .ok rows)
    (x z e l y) (em : e ∈ through es d) (pos : AtRow s p v x es d z e l y)
    (omit : e.uid ∈ Maturity.omitted s p es d) (i a b n) : l.action ≠ .net i a b n := by
  intro net
  obtain ⟨k,u,c,f,msg,cp,rfl,fd,_,_,term,_⟩ :=
    debit _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ em pos net
  have check := ((accepted ..).mp ok).1
  have miss := (Maturity.omitted_iff s p es d check e em).mp omit
  have no := Bool.eq_false_iff.mp miss
  rw [Ne, Catalog.sufficient_iff _ _ _ _ _ _ _ msg cp fd] at no
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,served,_⟩ :=
    (net_iff _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ em pos).mp net
  have same : Hearing.point p.law (stamped f c e) e.time =
      initial p.law (stamped f c e) e.time :=
    let pt := Maturity.point p.law (stamped f c e) e.time served.2.2.2.2.2.2.2
    pt.1.trans pt.2.symm
  apply no
  right; right
  rcases term.2 with mature | ⟨q,inBook,name,w,settingQ,_⟩
  · exact Or.inr (same ▸ mature)
  left
  have atKey := (listed _ _ _ check.1).mpr ⟨inBook,name⟩
  refine ⟨setting w,?_⟩
  change ((query s.entries (id f.d.passive.b)).bind Entry.setting).map setting = _
  simp [atKey,settingQ]



theorem posted_iff (s p v es d rows) (ok : review s p v es d = .ok rows)
    (x z ds l i a b n) (mem : (x,some (z,ds)) ∈ rows) :
    l ∈ z.lines ∧ l.action = .net i a b n ↔ Done s p v x es d z l i a b n := by
  constructor
  · rintro ⟨inside,net⟩
    obtain ⟨_,_,_,src,rfl⟩ := (accepted ..).mp ok
    obtain ⟨notes,hit,_⟩ := (Maturity.displayed ..).mp mem
    obtain ⟨u,y,reach⟩ := (Dates.Roles.onTape _ _ _ _ _ _ _ _ _ src _ _ _ _ hit).mp inside
    obtain ⟨mu,_,uid,_⟩ := Dates.Roles.belongs _ _ _ _ _ _ _ _ _ reach
    rw [cut] at mu
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp mu
    have pos : AtRow s p v x es d z e l y := reach
    obtain ⟨k,who,c,f,o,msg,cp,act,fd,g,t,sh,orig,aa,bb,sv,fa,fb,bar,yes,adm,qty⟩ :=
      (net_iff _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ em pos).mp net
    obtain ⟨j,w,b',f',m,q,_,source,_,_,term,cmp,_,_,_,la,lb⟩ :=
      debit _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ em pos net
    cases (Row.delivery.inj (msg.symm.trans m)).1
    cases Option.some.inj (cp.symm.trans q)
    cases Option.some.inj (fd.symm.trans source)
    rw [(eventTime e).1] at uid
    exact ⟨e,em,k,who,c,f,o,y,msg,uid,cp,act,fd,g,t,sh,orig,subjectAt f o orig,aa,bb,
      reach,sv,term,fa,fb,adm.2.1,bar,(permission _ _ _ _ g t).mpr ⟨yes,adm⟩,
      qty,cmp.2.1,by rw [net]; rfl,la,lb⟩
  rintro ⟨e,em,k,u,c,f,o,y,msg,_,cp,act,fd,g,t,sh,orig,_,aa,bb,reach,sv,_,fa,fb,_,bar,vote,qty,_⟩
  have pos : AtRow s p v x es d z e l y := reach
  obtain ⟨yes,adm⟩ := (permission _ _ _ _ g t).mp vote
  exact ⟨(Dates.Roles.belongs _ _ _ _ _ _ _ _ _ reach).2.1,
    (net_iff _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ em pos).mpr
      ⟨k,u,c,f,o,msg,cp,act,fd,g,t,sh,orig,aa,bb,sv,fa,fb,bar,yes,adm,qty⟩⟩




theorem switch_iff (v f c e) (mode : v.view.early = .whenReceived)
    (yes : LocalKey.Admission v (toggle (stamped f c e) true) e.time true) :
    LocalKey.Admission v (toggle (stamped f c e) false) e.time true ↔
      Mature (initial v (stamped f c e) e.time) f.d.passive.term := by
  have clock (x : Bool) :
      Hearing.point v (toggle (stamped f c e) x) e.time = initial v (stamped f c e) e.time :=
    (Maturity.point _ _ _ mode).1.trans (Maturity.point _ _ _ mode).2.symm
  have pair (x : Bool) :
      Hearing.adjusted v (toggle (stamped f c e) x) = (toggle (stamped f c e) x).d := by
    unfold Hearing.adjusted
    split <;> rfl
  constructor
  · rintro ⟨_,_,_,_,_,_,_,r,received,_,_,_,_,clear⟩
    change some e.time = some r at received
    cases Option.some.inj received
    rw [clock, pair] at clear
    exact clear.2.1.resolve_left (by intro h; cases h)
  intro mature
  obtain ⟨a,b,d,t,dir,obj,kind,r,received,sent,_,bornA,bornB,clear⟩ := yes
  change some e.time = some r at received
  cases Option.some.inj received
  rw [clock] at bornA bornB clear
  rw [pair] at clear
  refine ⟨a,b,d,t,dir,obj,kind,_,rfl,sent,?_,?_,?_,?_⟩
  · simp [operative,mode,Moment.through]
  · rw [clock]; exact bornA
  · rw [clock]; exact bornB
  rw [clock,pair]
  exact ⟨clear.1,Or.inr mature,clear.2.2⟩

theorem destination (s p v x xs e k who c f) (msg : e.what = .delivery k who)
    (cp : s.copies k = some c) (fd : s.acts c.act = some f)
    (reach : ReachedFirst s p v x xs e) : who = c.text.toParty := by
  obtain ⟨_,_,_,j,u,a,_,m,q,_,_,_,_,received⟩ := reach
  obtain ⟨rfl,rfl⟩ := Row.delivery.inj (((delivery ..).mpr msg).symm.trans m)
  change (register s).copies k = some a at q
  simp [register, cp, fd] at q
  subst a
  exact received.2.2.2.2.2.1




theorem sensitivity (s p v xs e k who c f) (msg : e.what = .delivery k who)
    (cp : s.copies k = some c) (fd : s.acts c.act = some f)
    (gap : (query s.entries (id f.d.passive.b)).bind Entry.setting = none)
    (mode : p.law.view.early = .whenReceived)
    (quiet : f.canPrepay = false) (silent : f.d.passive.permittedEarly = false) :
    sufficient s p v xs e = false ↔
      ∃ x ∈ worlds s, ReachedFirst s p v x xs e ∧
        Veto.reject v (Ban.terms (common s.entries s.bar) (caseFile f))
          (statement f f.d.notice.what) x = false ∧
        f.availableRight.allows true = true ∧
        LocalKey.Admission p.law (toggle (stamped f c e) true) e.time true ∧
        ¬ LocalKey.Admission p.law (toggle (stamped f c e) false) e.time true := by
  rw [sufficient,Bool.or_eq_false_iff]
  have relevant : dispense s p v xs e = false ↔ CanMatter s p v xs e c f := by
    rw [← possible_iff]
    simp [dispense,msg,cp,fd,Option.any,mode,quiet,silent]
  rw [relevant]
  constructor
  · rintro ⟨localFail,x,law,pact,r,b,h,a⟩
    refine ⟨x,(worlds_iff ..).mpr ⟨law,pact⟩,r,b,h,a,?_⟩
    intro neg
    have mature := (switch_iff _ _ _ _ mode a).mp neg
    have pass := (Catalog.sufficient_iff s p e k who c f msg cp fd).mpr
      (.inr (.inr (.inr mature)))
    simp [Maturity.sufficient,pass] at localFail
  rintro ⟨x,inBook,r,b,h,a,no⟩
  obtain ⟨law,pact⟩ := (worlds_iff ..).mp inBook
  have dest := destination _ _ _ _ _ _ _ _ _ _ msg cp fd r
  exact ⟨Maturity.mandatory s p e k who c f msg cp fd dest gap
    (fun m => no ((switch_iff _ _ _ _ mode a).mpr m)) a, x,law,pact,r,b,h,a⟩



theorem question_iff (s p v es d e k who c f)
    (ok : Maturity.Checked s es d) (em : e ∈ through es d)
    (msg : e.what = .delivery k who) (cp : s.copies k = some c) (fd : s.acts c.act = some f)
    (gap : (query s.entries (id f.d.passive.b)).bind Entry.setting = none)
    (mode : p.law.view.early = .whenReceived)
    (quiet : f.canPrepay = false) (silent : f.d.passive.permittedEarly = false) :
    (∃ ids, review s p v es d = .error (.earlyData ids) ∧ e.uid ∈ ids) ↔
      ∃ x ∈ worlds s, ReachedFirst s p v x es e ∧
        Veto.reject v (Ban.terms (common s.entries s.bar) (caseFile f))
          (statement f f.d.notice.what) x = false ∧
        f.availableRight.allows true = true ∧
        LocalKey.Admission p.law (toggle (stamped f c e) true) e.time true ∧
        ¬ LocalKey.Admission p.law (toggle (stamped f c e) false) e.time true := by
  rw [requested _ _ _ _ _ _ ok em, atCut _ _ _ _ _ _ (List.mem_filter.mp em).2]
  exact sensitivity _ _ _ _ _ _ _ _ _ msg cp fd gap mode quiet silent



def charge (k : Key) : Change → Nat
  | .net _ a b n => if k = a ∨ k = b then n else 0
  | _ => 0

def total (k : Key) (ls : List Line) :=
  ls.foldr (fun l n => charge k l.action + n) 0

theorem totalOffset (m r p u xs ls z k) (path : Admits m r p u xs ls z) :
    z.offset k = u.offset k + total k ls := by
  induction path with
  | nil => simp [total]
  | @next y _ _ l _ _ _ _ ih =>
    have step : (apply y l.action).offset k = y.offset k + charge k l.action := by
      cases l.action <;> simp [apply,charge]
    rw [ih,step,Nat.add_assoc]
    rfl



theorem account_iff (s p v es d rows) (ok : review s p v es d = .ok rows)
    (x z ds) (mem : (x,some (z,ds)) ∈ rows)
    (i q) (reg : query s.entries i = some q) (m n rest) :
    read s z d i = some (m,n,rest) ↔ z.failure = none ∧
      q.born.through d = true ∧ chronology q = true ∧ z.ledger.money (number i) = m ∧
      total (number i) z.lines = n ∧ m + n + rest = q.right.b.units := by
  obtain ⟨check,_,_,_,path,_⟩ := (permits ..).mp ⟨rows,ok,mem⟩
  cases err : z.failure with
  | some issue => simp [read,position,err]
  | none =>
    simp only [Retains,err] at path
    have start : Lawful (book s v x) {} := fun _ _ _ => Nat.zero_le _
    have lawful := (allSteps (steps (detail path)) start 0).1
    obtain ⟨inside,rfl⟩ := (listed _ _ _ check.1).mp reg
    have limit : used z.ledger (number (id q.right.b)) ≤ q.right.b.units :=
      lawful _ _ (title s v x q check.1 inside)
    have sum := totalOffset _ _ _ _ _ _ _ (number (id q.right.b)) path
    simp only [Nat.zero_add] at sum
    cases born : q.born.through d <;> cases dates : chronology q <;>
      simp [read,position,reg,err,born,dates,used,sum] at limit ⊢
    omega

end Dogma.Offset.Register.Audit.Catalog.History
