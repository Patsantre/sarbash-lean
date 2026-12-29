import Dogma.FutureDraft





set_option autoImplicit false
namespace Dogma.Cession.Prospect.FutureDescription.Whole
open Individual Named.General.Sums

inductive Words where
  | onBirth | firstBirth
  | onTransfer
  | onWaitDay
  | unstated
  deriving DecidableEq, Repr



structure Document where
  terms : Agreement
  project : Option Deal
  sources : List Draft.Origin
  sourcesComplete : Bool
  pages : List (Version × Words)
  textComplete : Bool

def file (d : Document) : Draft.File :=
  ⟨d.terms,d.project,d.sources,d.sourcesComplete,d.pages.map Prod.fst,d.textComplete⟩

def pagesAt (d : Document) := d.pages.filter fun p => current d.terms p.1

theorem projection_pages (d : Document) :
    (file d).versions.filter (current (file d).terms) = (pagesAt d).map Prod.fst := by
  change (d.pages.map Prod.fst).filter (current d.terms) = _
  unfold pagesAt
  induction d.pages with
  | nil => rfl
  | cons p ps ih => simp only [List.map,List.filter_cons]; split <;> simp_all

def read (d : Document) : Result (Way × Words) :=
  nextStep (Draft.examine (file d)) fun w =>
    match pagesAt d with
    | [p] => .ok (w,p.2)
    | _ => .stop (.ask .versions)

def Written (d : Document) (w : Way) (c : Words) :=
  Draft.Prospective (file d) ∧ d.textComplete = true ∧
    (∃ v, pagesAt d = [(v,c)] ∧ v.assented = some true ∧ v.way = w) ∧
    Draft.stated w = true

theorem read_iff (d w c) : read d = .ok (w,c) ↔ Written d w c := by
  unfold read Written
  simp only [next_ok,Draft.examine_iff,Draft.Original,projection_pages]
  change (∃ a, (Draft.Prospective (file d) ∧ (d.textComplete = true ∧ _) ∧ _) ∧ _) ↔ _
  cases pagesAt d with
  | nil => simp
  | cons p ps =>
    obtain ⟨v,s⟩ := p
    cases ps <;> simp [and_assoc]
    intro _ _
    constructor
    · rintro ⟨u,a,rfl,rfl⟩
      exact ⟨rfl,u,rfl,a⟩
    rintro ⟨rfl,u,rfl,a⟩
    exact ⟨u,a,rfl,rfl⟩

theorem examined (d w) : Draft.examine (file d) = .ok w ↔ ∃ c, Written d w c := by
  simp only [Draft.examine_iff,Draft.Original,projection_pages,Written]
  cases pagesAt d with
  | nil => simp
  | cons p ps =>
    obtain ⟨v,c⟩ := p
    cases ps <;> simp [file,and_assoc]

theorem original (d w c) (a : Written d w c) :
    ∃ v, (v,c) ∈ d.pages ∧ AtSigning d.terms v ∧ v.assented = some true ∧ v.way = w := by
  obtain ⟨v,e,s,h⟩ := a.2.2.1
  have m : (v,c) ∈ pagesAt d := by rw [e]; simp
  obtain ⟨u,k⟩ := List.mem_filter.mp m
  exact ⟨v,u,(current_iff ..).mp k,s,h⟩



structure History where
  obligationBorn : Option Moment
  entry : Option Entry
  book : Book
  seen : Moment
  deriving Repr, DecidableEq

def view (d : Document) (h : History) (x : Sale) : Input :=
  ⟨d.terms,h.obligationBorn,x,(file d).versions,d.textComplete,h.entry,h.book,h.seen⟩

def pool (d : Document) (h : History) :=
  h.book.claims.filter fun x =>
    d.project == some x.right.b.deal && x.right.b.creditor == d.terms.seller &&
      d.terms.agreed.earlier x.born && x.born.through h.seen

def InProject (d : Document) (h : History) (x : Sale) :=
  x ∈ h.book.claims ∧ d.project = some x.right.b.deal ∧
  x.right.b.creditor = d.terms.seller ∧ d.terms.agreed.earlier x.born = true ∧
  x.born.through h.seen = true

theorem pool_iff (d h x) : x ∈ pool d h ↔ InProject d h x := by
  simp [pool,InProject,List.mem_filter,and_assoc]

theorem continuation (d h x) (m : InProject d h x) :
    Draft.Continuation (file d) (view d h x) := ⟨rfl,m.2.1,rfl,rfl⟩

theorem sameText (d h x w c) (a : Written d w c) (m : InProject d h x) :
    Signed (view d h x) w := by
  rw [← signed_iff,← Draft.preserves _ _ (continuation d h x m),Draft.signedWay_iff]
  exact ((Draft.examine_iff ..).mp ((examined ..).mpr ⟨c,a⟩)).2.1



def consistent (d : Document) (h : History) :=
  d.sources.all fun b => !(b.seller == d.terms.seller && d.project == some b.project) ||
    h.obligationBorn == some b.born

def Consistent (d : Document) (h : History) :=
  ∀ b ∈ d.sources, b.seller = d.terms.seller → d.project = some b.project →
    h.obligationBorn = some b.born

theorem consistent_iff (d h) : consistent d h = true ↔ Consistent d h := by
  simp only [consistent,Consistent,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true,
    Bool.and_eq_true,beq_iff_eq]
  apply forall_congr'; intro b
  apply forall_congr'; intro _
  by_cases a : b.seller = d.terms.seller <;>
    by_cases p : d.project = some b.project <;> simp [a,p]



def permits (d : Document) (h : History) (r : Limit) (x : Sale) : Words → Bool
  | .onBirth => decide (r = .birth)
  | .firstBirth => decide (r = .birth) && (pool d h).all (fun y => x.born.through y.born)
  | .onTransfer => decide (r = .transfer)
  | .onWaitDay => decide (r = .transfer) && d.terms.waitUntil.any
      (fun t => whenAt d.terms x x.born == some t)
  | .unstated => true

def Allowed (d : Document) (h : History) (r : Limit) (x : Sale) : Words → Prop
  | .onBirth => r = .birth
  | .firstBirth => r = .birth ∧ ∀ y, InProject d h y → x.born.through y.born = true
  | .onTransfer => r = .transfer
  | .onWaitDay => r = .transfer ∧
      ∃ t, d.terms.waitUntil = some t ∧ whenAt d.terms x x.born = some t
  | .unstated => True

theorem permits_iff (d h r x c) : permits d h r x c = true ↔ Allowed d h r x c := by
  cases c <;> simp [permits,Allowed,List.all_eq_true,pool_iff]
  cases d.terms.waitUntil <;> simp [Option.any]

abbrev Query := Limit × Sale

def queries (d : Document) (h : History) : List Query :=
  match read d with
  | .stop _ => []
  | .ok (_,c) =>
    if consistent d h then
      (((pool d h).map (Prod.mk Limit.birth)) ++
        ((pool d h).map (Prod.mk Limit.transfer))).filter fun p => permits d h p.1 p.2 c
    else []

def Admissible (d : Document) (h : History) (r : Limit) (x : Sale) :=
  Consistent d h ∧ InProject d h x ∧ ∃ w c, Written d w c ∧ Allowed d h r x c

theorem queries_iff (d h r x) : (r,x) ∈ queries d h ↔ Admissible d h r x := by
  have merge (z : Query) (xs ys : List Query) : z ∈ xs ++ ys ↔ z ∈ xs ∨ z ∈ ys := by
    induction xs with
    | nil => simp
    | cons y xs ih => simp [ih,or_assoc]
  simp only [Admissible,← read_iff,← consistent_iff]
  cases k : read d with
  | stop e => simp [queries,k]
  | ok p =>
    obtain ⟨w,c⟩ := p
    cases l : consistent d h <;> cases r <;>
      simp [queries,k,l,List.mem_filter,merge,List.mem_map,permits_iff,pool_iff,and_assoc]

structure Pick where
  limit : Limit
  date : Moment
  claim : Sale
  deriving DecidableEq, Repr

def inspect (d : Document) (h : History) (p : Query) : Option Pick :=
  match assess (view d h p.2) p.1 with
  | .ok q => some ⟨p.1,q.clause.date,p.2⟩
  | .stop _ => none

def options (d : Document) (h : History) := (queries d h).filterMap (inspect d h)



def Match (d : Document) (h : History) (p : Pick) :=
  let i := view d h p.claim
  Consistent d h ∧ InProject d h p.claim ∧ Applies i ∧
  ∃ w c, Written d w c ∧ Allowed d h p.limit p.claim c ∧
    deadline i p.limit = some p.date ∧
    ∃ q, Prepared i p.limit p.date w q ∧ Data i q.clause ∧ UniqueTarget i q

theorem dateOf (i r t w q) (v : Prepared i r t w q) : q.clause.date = t := by
  cases w with
  | words | onlyLive => rw [show q = _ from v]; rfl
  | register _ _ => obtain ⟨_,_,_,rfl⟩ := v; rfl

theorem local_iff (d h r t x) :
    Match d h ⟨r,t,x⟩ ↔ Admissible d h r x ∧
      deadline (view d h x) r = some t ∧ ∃ q, Complies (view d h x) r q := by
  constructor
  · rintro ⟨k,m,a,w,c,s,l,u,q,b,j,e⟩
    exact ⟨⟨k,m,w,c,s,l⟩,u,q,⟨a,w,sameText d h x w c s m,t,u,b⟩,j,e⟩
  rintro ⟨⟨k,m,w,c,s,l⟩,u,q,⟨a,w',s',t',u',b⟩,j,e⟩
  have ew := Result.ok.inj (((signed_iff ..).mpr s').symm.trans
    ((signed_iff ..).mpr (sameText d h x w c s m)))
  have et := Option.some.inj (u'.symm.trans u)
  subst w' t'
  exact ⟨k,m,a,w,c,s,l,u,q,b,j,e⟩

theorem filter_mem {α β : Type} (xs : List α) (f : α → Option β) (y : β) :
    y ∈ xs.filterMap f ↔ ∃ x ∈ xs, f x = some y := by
  induction xs with
  | nil => simp [List.filterMap]
  | cons x xs ih =>
    cases e : f x <;> simp [List.filterMap,e] at ih ⊢ <;> simp [ih,eq_comm]

theorem options_iff (d h p) : p ∈ options d h ↔ Match d h p := by
  obtain ⟨r,t,x⟩ := p
  rw [options,filter_mem,local_iff]
  constructor
  · rintro ⟨⟨s,y⟩,m,e⟩
    cases a : assess (view d h y) s with
    | stop u => simp [inspect,a] at e
    | ok q =>
      have eq : Pick.mk s q.clause.date y = ⟨r,t,x⟩ := by simpa [inspect,a] using e
      cases eq
      have g := (assess_iff ..).mp a
      obtain ⟨_,w,_,t,v,b⟩ := g.1
      exact ⟨(queries_iff ..).mp m,by rw [dateOf _ _ _ _ _ b]; exact v,q,g⟩
  rintro ⟨m,e,q,g⟩
  obtain ⟨_,w,_,t',u,b⟩ := g.1
  have ht := (dateOf _ _ _ _ _ b).trans (Option.some.inj (u.symm.trans e))
  exact ⟨(r,x),(queries_iff ..).mpr m,by simp [inspect,(assess_iff ..).mpr g,ht]⟩

end Dogma.Cession.Prospect.FutureDescription.Whole
