import Dogma.OffsetLinkedInput

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Dogma.Offset.Register.Audit.Catalog.Linked



def Ready (j : Journal) (a : Choice) :=
  let s := source j a
  Maturity.Checked j.src j.tape j.date ∧
  (∀ e ∈ slice j, History.sufficient s j.policy j.social j.tape e = true) ∧
  Dates.Roles.Valid (basis s) (register s) (common s.entries s.bar) (j.tape.map action) j.date

def path (j : Journal) (a : Choice) (x : World) (z : Roll) :=
  let s := source j a
  Retains (.grounded (docs s)) (book s j.social x) (Dates.Roles.runPolicy j.policy)
    {} ((slice j).map action) z

def notes (j : Journal) (a : Choice) (x : World) :=
  let s := source j a
  Maturity.explain (Maturity.omitted s j.policy j.tape j.date)
    (Detail.explainRows (.grounded (docs s)) (book s j.social x)
      (Dates.Roles.runPolicy j.policy) {} ((slice j).map action))

theorem branch_iff (j a x z ds) :
    (∃ rows, run j a = .ok rows ∧ (x,some (z,ds)) ∈ rows) ↔
    Ready j a ∧ x ∈ History.worlds j.src ∧ path j a x z ∧ ds = notes j a x := by
  obtain ⟨c,p⟩ := sameChecks j a
  rw [run,History.permits]
  simp only [Ready,path,notes,slice,(unchanged j a).2.2.2.2,Maturity.Checked,c,p,and_assoc]



theorem ready_iff (j a) : (∃ rows, run j a = .ok rows) ↔ Ready j a := by
  constructor
  · rintro ⟨rows,h⟩
    obtain ⟨x,z,ds,hit⟩ := (History.populated _ _ _ _ _ _ h).1
    exact ((branch_iff ..).mp ⟨rows,h,hit⟩).1
  intro valid
  obtain ⟨x,mem⟩ := valid.2.2.2.2
  have key : x ∈ History.worlds j.src := by rw [← (unchanged j a).2.2.2.2]; exact mem
  obtain ⟨rows,ok,_⟩ := (branch_iff j a x _ _).mpr ⟨valid,key,(advance_iff ..).mp rfl,rfl⟩
  exact ⟨rows,ok⟩

theorem complete_iff (j a x z ds) :
    (∃ rows, (a,Except.ok rows) ∈ review j ∧ (x,some (z,ds)) ∈ rows) ↔
    a ∈ choices j ∧ Ready j a ∧ x ∈ History.worlds j.src ∧ path j a x z ∧ ds = notes j a x := by
  simp only [returned_iff,← branch_iff, and_assoc,← exists_and_left]



theorem filled (j a) (mem : a ∈ choices j) (e) (em : e ∈ slice j)
    (k who c f) (msg : e.what = .delivery k who) (cp : j.src.copies k = some c)
    (fd : j.src.acts c.act = some f) :
    ∃ g t, (source j a).copies k = some c ∧ (source j a).acts c.act = some g ∧
       (query (source j a).entries (id g.d.passive.b)).bind Entry.setting = some t := by
  have found : ∃ g, (source j a).acts c.act = some g ∧ g.d.passive.b = f.d.passive.b := by
    cases a with
    | none => exact ⟨f,fd,rfl⟩
    | some q =>
      obtain ⟨b,x⟩ := q
      refine ⟨mark b x f,by simp [source,fill,fd],?_⟩
      unfold mark; split <;> rfl
  obtain ⟨g,fg,same⟩ := found
  have copy := (congrFun (unchanged j a).1 k).trans cp
  cases miss : (query j.src.entries (id f.d.passive.b)).bind Entry.setting with
  | some t =>
    refine ⟨g,t,copy,fg,?_⟩
    rw [same]
    cases a with
    | none => exact miss
    | some q =>
      obtain ⟨b,x⟩ := q
      rw [source,lookup]
      cases qr : query j.src.entries (id f.d.passive.b) with
      | none => simp [qr] at miss
      | some u =>
        simp [qr] at miss
        simp [put,miss]
  | none =>
    have hole : f ∈ holes j := (holes_iff ..).mpr ⟨e,em,⟨k,who,c,msg,cp,fd⟩,miss⟩
    cases dom : domain j with
    | fixed =>
      have empty : holes j = [] := by
        unfold domain at dom
        cases n : holes j with
        | nil => rfl
        | cons h hs => rw [n] at dom; dsimp only at dom; split at dom <;> contradiction
      simp [empty] at hole
    | outside => simp [choices,dom] at mem
    | shared b =>
      have key := ((shared_iff ..).mp dom).2.2 f hole
      simp only [choices,dom,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      · exact ⟨g,clause b false,copy,fg,by rw [same,key.1]; exact (synchronized j b dom false).1⟩
      exact ⟨g,clause b true,copy,fg,by rw [same,key.1]; exact (synchronized j b dom true).1⟩

def Valid (j : Journal) (a : Choice) :=
  let s := source j a
  Maturity.Checked j.src j.tape j.date ∧
  Dates.Roles.Valid (basis s) (register s) (common s.entries s.bar) (j.tape.map action) j.date

theorem valid_iff (j a) (mem : a ∈ choices j) : Ready j a ↔ Valid j a := by
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  rintro ⟨ok,valid⟩
  refine ⟨ok,?_,valid⟩
  intro e em
  have fine : Catalog.sufficient (source j a) j.policy e = true := by
    cases msg : e.what with
    | payment => simp [Catalog.sufficient,msg]
    | delivery k who =>
      obtain ⟨c,f,_,cp,fd,_⟩ := (authentic ..).mp (Maturity.paper _ _ _ ok _ em _ _ msg)
      obtain ⟨g,t,q,act,yes⟩ := filled j a mem e em k who c f msg cp fd
      exact (Catalog.sufficient_iff _ _ _ _ _ _ _ msg q act).mpr
        (Or.inr (Or.inr (Or.inl ⟨setting t, congrArg (Option.map setting) yes⟩)))
  simp [History.sufficient,Maturity.sufficient,fine]



inductive Reach where
  | paired
  | positive
  deriving Repr, DecidableEq

def test (j : Journal) (b : Bond) (r : Reach) (x : World) (e : Event)
    (c : Copy) (f : Hearing.File) :=
  History.possible (fill j.src b true) j.policy j.social x j.tape e c f &&
  !due (initial j.policy.law (stamped f c e) e.time) f.d.passive.term &&
  (r == .positive || History.live (fill j.src b false) j.policy j.social x j.tape e)

def Contrast (j : Journal) (b : Bond) (r : Reach) (x : World) (e : Event)
    (c : Copy) (f : Hearing.File) :=
  let yes := fill j.src b true
  History.ReachedFirst yes j.policy j.social x j.tape e ∧
  Veto.reject j.social (Ban.terms (common yes.entries yes.bar) (caseFile f))
    (statement f f.d.notice.what) x = false ∧
  f.availableRight.allows true = true ∧
  LocalKey.Admission j.policy.law (toggle (stamped f c e) true) e.time true ∧
  ¬ LocalKey.Admission j.policy.law (toggle (stamped f c e) false) e.time true ∧
  (r = .positive ∨ History.ReachedFirst (fill j.src b false) j.policy j.social x j.tape e)

theorem test_iff (j b r x e c f) (mode : j.policy.law.view.early = .whenReceived) :
    test j b r x e c f = true ↔ Contrast j b r x e c f := by
  simp only [test,History.possible,Contrast,Bool.and_eq_true,Bool.not_eq_true',
    Bool.or_eq_true,beq_iff_eq,History.live_iff,LocalKey.possible,and_assoc]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro yes
  rw [History.switch_iff _ _ _ _ mode yes,← due_iff,Bool.eq_false_iff]

def affects (j : Journal) (b : Bond) (r : Reach) (x : World) (e : Event) :=
  match e.what with
  | .payment _ => false
  | .delivery k _ => (j.src.copies k).any fun (c : Copy) =>
      (gap j.src e).any fun f => test j b r x e c f



def Depends (j : Journal) (b : Bond) (r : Reach) (x : World) (e : Event) :=
  ∃ k who c f, e.what = .delivery k who ∧ j.src.copies k = some c ∧
    j.src.acts c.act = some f ∧ f.d.passive.b = b ∧
    (query j.src.entries (id b)).bind Entry.setting = none ∧ Contrast j b r x e c f

theorem affects_iff (j b r x e) (shared : domain j = .shared b)
    (mode : j.policy.law.view.early = .whenReceived) (em : e ∈ slice j) :
    affects j b r x e = true ↔ Depends j b r x e := by
  have any {α : Type} (a : Option α) (p : α → Bool) :
      a.any p = true ↔ ∃ t, a = some t ∧ p t = true := by cases a <;> simp [Option.any]
  cases msg : e.what with
  | payment => simp [affects,Depends,msg]
  | delivery k who =>
    simp only [affects,msg,any,test_iff _ _ _ _ _ _ _ mode]
    constructor
    · rintro ⟨c,cp,f,gapF,t⟩
      obtain ⟨⟨u,w,q,h,m,fd⟩,g⟩ := (gap_iff ..).mp gapF
      cases (Row.delivery.inj (msg.symm.trans h)).1
      cases Option.some.inj (cp.symm.trans m)
      have mem : f ∈ holes j := (holes_iff ..).mpr ⟨e,em,(gap_iff ..).mp gapF⟩
      have key := ((shared_iff ..).mp shared).2.2 f mem
      rw [key.1] at g
      exact ⟨k,who,c,f,msg,cp,fd,key.1,g,t⟩
    rintro ⟨l,u,c,f,m,cp,fd,key,g,t⟩
    cases (Row.delivery.inj (msg.symm.trans m)).1
    exact ⟨c,cp,f,(gap_iff ..).mpr ⟨⟨_,_,_,msg,cp,fd⟩,by rwa [key]⟩,t⟩


theorem tied (j b r x e) (shared : domain j = .shared b) (em : e ∈ slice j)
    (h : Depends j b r x e) :
    ∃ k who c f, e.what = .delivery k who ∧ j.src.copies k = some c ∧
      j.src.acts c.act = some f ∧ Contrast j b r x e c f ∧
      ∀ y, (fill j.src b y).acts c.act = some (toggle f y) ∧
        (query (fill j.src b y).entries (id b)).bind Entry.setting = some (clause b y) := by
  obtain ⟨k,u,c,f,m,cp,fd,key,miss,contrast⟩ := h
  have mem : f ∈ holes j := (holes_iff ..).mpr ⟨e,em,⟨k,u,c,m,cp,fd⟩,by rwa [key]⟩
  refine ⟨k,u,c,f,m,cp,fd,contrast,fun y => ?_⟩
  have both := synchronized j b shared y
  exact ⟨both.2.1 _ _ fd mem,both.1⟩

structure Demand where
  question : Option Name
  deliveries : List Key
  byWorld : List (World × List Key)
  deriving Repr, DecidableEq

def ids (j : Journal) (p : Event → Bool) := ((slice j).filter p).map Item.uid

def collect (j : Journal) (b : Bond) (r : Reach) : Demand :=
  let ws := History.worlds j.src
  let ks := ids j (fun e => ws.any fun x => affects j b r x e)
  ⟨if ks.isEmpty then none else some (id b),ks,ws.map fun x => (x,ids j (affects j b r x))⟩



def ask (j : Journal) (r : Reach := .paired) : Except Fault (Option Demand) :=
  match domain j with
  | .fixed => (run j none).map fun _ => some ⟨none,[],(History.worlds j.src).map (·,[])⟩
  | .outside => (run j none).map fun _ => none
  | .shared b =>
    match run j (some (b,false)),run j (some (b,true)) with
    | .error u,_ => .error u
    | _,.error u => .error u
    | .ok _,.ok _ =>
      .ok (if j.policy.law.view.early = .whenReceived then some (collect j b r) else none)

theorem ask_iff (j b r d) (shared : domain j = .shared b) :
    ask j r = .ok (some d) ↔
      Ready j (some (b,false)) ∧ Ready j (some (b,true)) ∧
      j.policy.law.view.early = .whenReceived ∧ collect j b r = d := by
  rw [ask,shared,← ready_iff,← ready_iff]
  cases h : run j (some (b,false)) <;> cases k : run j (some (b,true)) <;> simp [h,k]

theorem ids_iff (j p i) : i ∈ ids j p ↔ ∃ e ∈ slice j, p e = true ∧ e.uid = i := by
  simp [ids,List.mem_map,List.mem_filter,and_assoc]

theorem version_iff (j b r d x ks) (shared : domain j = .shared b)
    (ok : ask j r = .ok (some d)) :
    (x,ks) ∈ d.byWorld ↔ x ∈ History.worlds j.src ∧ ks = ids j (affects j b r x) := by
  obtain ⟨_,_,_,rfl⟩ := (ask_iff _ _ _ _ shared).mp ok
  simp only [collect,List.mem_map,Prod.mk.injEq]
  exact ⟨fun ⟨_,u,rfl,h⟩ => ⟨u,h.symm⟩,fun ⟨u,h⟩ => ⟨x,u,rfl,h.symm⟩⟩

theorem deliveries_iff (j b r d i) (shared : domain j = .shared b)
    (ok : ask j r = .ok (some d)) :
    i ∈ d.deliveries ↔ ∃ e ∈ slice j, e.uid = i ∧
      ∃ x ∈ History.worlds j.src, Depends j b r x e := by
  obtain ⟨_,_,mode,rfl⟩ := (ask_iff _ _ _ _ shared).mp ok
  simp only [collect,ids_iff,List.any_eq_true]
  constructor
  · rintro ⟨e,m,⟨x,w,h⟩,eq⟩
    exact ⟨e,m,eq,x,w,(affects_iff _ _ _ _ _ shared mode m).mp h⟩
  rintro ⟨e,m,eq,x,w,h⟩
  exact ⟨e,m,⟨x,w,(affects_iff _ _ _ _ _ shared mode m).mpr h⟩,eq⟩

theorem question_iff (j b r d n) (shared : domain j = .shared b)
    (ok : ask j r = .ok (some d)) :
    d.question = some n ↔ n = id b ∧
      ∃ e ∈ slice j, ∃ x ∈ History.worlds j.src, Depends j b r x e := by
  have someId : (∃ i, i ∈ d.deliveries) ↔
      ∃ e ∈ slice j, ∃ x ∈ History.worlds j.src, Depends j b r x e := by
    simp only [deliveries_iff _ _ _ _ _ shared ok]
    exact ⟨fun ⟨_,e,m,_,h⟩ => ⟨e,m,h⟩,fun ⟨e,m,h⟩ => ⟨_,e,m,rfl,h⟩⟩
  rw [← someId]
  obtain ⟨_,_,_,rfl⟩ := (ask_iff _ _ _ _ shared).mp ok
  change (if (collect j b r).deliveries.isEmpty then none else some (id b)) = some n ↔ _
  cases (collect j b r).deliveries with
  | nil => simp [List.isEmpty]
  | cons k ks =>
    rw [if_neg (show ¬ List.isEmpty (k :: ks) = true by simp [List.isEmpty])]
    exact ⟨fun h => ⟨(Option.some.inj h).symm,_,List.mem_cons_self ..⟩,
      fun h => congrArg some h.1.symm⟩



def Comparable (j : Journal) (b : Bond) :=
  j.policy.law.view.early = .whenReceived ∧ ∀ t : Bool, Valid j (some (b,t))

theorem compare_iff (j b r d) (shared : domain j = .shared b) :
    ask j r = .ok (some d) ↔ Comparable j b ∧ collect j b r = d := by
  have m (t : Bool) : some (b,t) ∈ choices j := by cases t <;> simp [choices,shared]
  rw [ask_iff _ _ _ _ shared,valid_iff _ _ (m false),valid_iff _ _ (m true)]
  exact ⟨fun ⟨h,k,u,t⟩ => ⟨⟨u,fun z => by cases z; exact h; exact k⟩,t⟩,
    fun ⟨⟨u,g⟩,t⟩ => ⟨g false,g true,u,t⟩⟩

theorem request_iff (j b r n) (shared : domain j = .shared b) :
    (∃ d, ask j r = .ok (some d) ∧ d.question = some n) ↔
    Comparable j b ∧ n = id b ∧
      ∃ e ∈ slice j, ∃ x ∈ History.worlds j.src, Depends j b r x e := by
  constructor
  · rintro ⟨d,ok,h⟩
    exact ⟨((compare_iff _ _ _ _ shared).mp ok).1,(question_iff _ _ _ _ _ shared ok).mp h⟩
  rintro ⟨facts,h⟩
  have ok := (compare_iff j b r _ shared).mpr ⟨facts,rfl⟩
  exact ⟨_,ok,(question_iff _ _ _ _ _ shared ok).mpr h⟩

theorem delivery_iff (j b r i) (shared : domain j = .shared b) :
    (∃ d, ask j r = .ok (some d) ∧ i ∈ d.deliveries) ↔
    Comparable j b ∧ ∃ e ∈ slice j, e.uid = i ∧
      ∃ x ∈ History.worlds j.src, Depends j b r x e := by
  constructor
  · rintro ⟨d,ok,h⟩
    exact ⟨((compare_iff _ _ _ _ shared).mp ok).1,(deliveries_iff _ _ _ _ _ shared ok).mp h⟩
  rintro ⟨facts,h⟩
  have ok := (compare_iff j b r _ shared).mpr ⟨facts,rfl⟩
  exact ⟨_,ok,(deliveries_iff _ _ _ _ _ shared ok).mpr h⟩



theorem oneAnswer (j b a result) (shared : domain j = .shared b)
    (mem : (a,result) ∈ review j) :
    ∃ t : Bool, a = some (b,t) ∧
      (query (source j a).entries (id b)).bind Entry.setting = some (clause b t) ∧
      ∀ i f, j.src.acts i = some f → f ∈ holes j →
        (source j a).acts i = some (toggle f t) := by
  have m := ((returned_iff ..).mp mem).1
  simp only [choices,shared,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · have h := synchronized j b shared false
    exact ⟨false,rfl,h.1,h.2.1⟩
  have h := synchronized j b shared true
  exact ⟨true,rfl,h.1,h.2.1⟩


theorem splitAt (j : Journal) (e) (ok : Maturity.Checked j.src j.tape j.date)
    (em : e ∈ slice j) : ∃ ys, slice j = History.prior j.tape e ++ e :: ys := by
  have split (xs : List Event) (m : e ∈ xs) : ∃ us vs, xs = us ++ e :: vs := by
    induction xs with
    | nil => contradiction
    | cons a xs ih =>
      cases m with
      | head => exact ⟨[],xs,rfl⟩
      | tail _ k =>
        obtain ⟨us,vs,eq⟩ := ih k
        exact ⟨a::us,vs,congrArg (a :: ·) eq⟩
  obtain ⟨us,vs,eq⟩ := split _ em
  have ord : Trace.Admissible (slice j) := (Trace.ordered_iff ..).mp ok.2.1
  rw [eq] at ord
  have h := History.prior_exact _ _ _ ord
  rw [← eq] at h
  have cut : History.prior (slice j) e = History.prior j.tape e :=
    History.prior_cut _ _ _ (List.mem_filter.mp em).2
  exact ⟨vs,by rw [← cut,h,eq]⟩

def past (j : Journal) (a : Choice) (x : World) (e : Event) :=
  History.past (source j a) j.policy j.social x j.tape e



def InLog (j : Journal) (a : Choice) (x : World) (e : Event) :=
  ∃ rows z ds, (a,Except.ok rows) ∈ review j ∧ (x,some (z,ds)) ∈ rows ∧
    (past j a x e).failure = none ∧
    (∃ ls, z.lines = (past j a x e).lines ++ ls) ∧
    Extend.Preserves (past j a x e).ledger z.ledger ∧
    ∃ r : Detail.Report, (e.uid,some r) ∈ ds

theorem inLog (j a x e) (m : a ∈ choices j) (ok : Valid j a)
    (w : x ∈ History.worlds j.src) (em : e ∈ slice j)
    (live : History.ReachedFirst (source j a) j.policy j.social x j.tape e) :
    InLog j a x e := by
  obtain ⟨ys,eq⟩ := splitAt j e ok.1 em
  let s := source j a
  let reg := book s j.social x
  let pol := Dates.Roles.runPolicy j.policy
  let paper := Copies.grounded (docs s)
  let z := advance paper reg pol {} ((slice j).map action)
  have reach := (History.live_iff ..).mpr live
  obtain ⟨fine,why⟩ := (Bool.and_eq_true ..).mp reach
  have good : (past j a x e).failure = none := Option.isNone_iff_eq_none.mp fine
  have exp : (Detail.cause paper reg pol (past j a x e).ledger (action e)).isSome = true := why
  obtain ⟨r,hit⟩ : ∃ r, Detail.cause paper reg pol (past j a x e).ledger (action e) = some r := by
    cases k : Detail.cause paper reg pol (past j a x e).ledger (action e) with
    | none => rw [k] at exp; contradiction
    | some r => exact ⟨r,rfl⟩
  obtain ⟨rows,one,mem⟩ := (complete_iff j a x z _).mpr
    ⟨m,(valid_iff _ _ m).mpr ok,w,(advance_iff ..).mp rfl,rfl⟩
  have extend : z = Extend.resume paper reg pol (past j a x e) ((e::ys).map action) := by
    dsimp only [z]
    rw [eq,List.map_append,Extend.append]
    rfl
  refine ⟨rows,z,_,one,mem,good,?_,?_,?_⟩
  · rw [extend]; exact (Extend.continued ..).1
  · rw [extend]; exact (Extend.continued ..).2.1
  have cause : (e.uid,some r) ∈ Detail.explainRows paper reg pol {} ((slice j).map action) := by
    rw [eq,List.map_append,Detail.appendix]
    apply List.mem_append_of_mem_right
    change _ ∈ (match (past j a x e).failure with
      | some _ => []
      | none => Detail.explainRows paper reg pol (past j a x e).ledger ((e::ys).map action))
    rw [good]
    simp only [List.map_cons,Detail.explainRows,hit,(eventTime e).1]
    exact List.mem_cons_self ..
  let skipped := Maturity.omitted s j.policy j.tape j.date
  exact ⟨Maturity.clarify skipped e.uid r,
    List.mem_map_of_mem (fun q : Detail.Record => (q.1,q.2.map (Maturity.clarify skipped q.1))) cause⟩

theorem pairedHistories (j b d i) (shared : domain j = .shared b)
    (ok : ask j .paired = .ok (some d)) (listed : i ∈ d.deliveries) :
    ∃ e ∈ slice j, e.uid = i ∧ ∃ x ∈ History.worlds j.src,
      Depends j b .paired x e ∧ ∀ t : Bool, InLog j (some (b,t)) x e := by
  obtain ⟨e,em,uid,x,w,h⟩ := (deliveries_iff _ _ _ _ _ shared ok).mp listed
  refine ⟨e,em,uid,x,w,h,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,pos,_,_,_,_,neg⟩ := h
  intro t
  have m : some (b,t) ∈ choices j := by cases t <;> simp [choices,shared]
  apply inLog _ _ _ _ m (((compare_iff _ _ _ _ shared).mp ok).1.2 t) w em
  cases t
  · exact neg.resolve_left (by intro h; cases h)
  exact pos

end Dogma.Offset.Register.Audit.Catalog.Linked
