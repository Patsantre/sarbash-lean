import Dogma.FutureWhole





set_option autoImplicit false
namespace Dogma.Cession.Prospect.FutureDescription.Whole
open Individual Named.General.Sums

theorem singleText {d : Document} {w w' : Way} {c c' : Words}
    (a : Written d w c) (b : Written d w' c') : w = w' ∧ c = c' :=
  Prod.mk.inj (Result.ok.inj (((read_iff ..).mpr a).symm.trans ((read_iff ..).mpr b)))

theorem oneDate (d h r s t x y) (a : Match d h ⟨r,t,x⟩) (b : Match d h ⟨s,t,y⟩) :
    x = y := by
  obtain ⟨_,_,_,w,c,f,_,_,q,g,_,u⟩ := a
  obtain ⟨_,_,_,w',c',f',_,_,q',g',_,u'⟩ := b
  obtain ⟨rfl,rfl⟩ := singleText f f'
  apply u.2.2.2 y
  cases w with
  | words | onlyLive =>
    rw [show q = _ from g]
    rw [show q' = _ from g'] at u'
    exact u'.2.2.1
  | register _ _ =>
    obtain ⟨e,i,_,rfl⟩ := g
    obtain ⟨j,k,_,rfl⟩ := g'
    have he := Option.some.inj (i.1.symm.trans k.1)
    subst j
    exact u'.2.2.1

theorem firstMoment (d h p w) (a : Written d w .firstBirth) (b : Match d h p) :
    p.limit = .birth ∧ p.date = p.claim.born ∧
      ∀ y, InProject d h y → p.date.through y.born = true := by
  obtain ⟨_,_,_,_,_,f,k,t,_⟩ := b
  rw [← (singleText a f).2] at k
  obtain ⟨e,l⟩ := k
  rw [e] at t
  have eq : p.claim.born = p.date := Option.some.inj t
  exact ⟨e,eq.symm,by rw [← eq]; exact l⟩

theorem firstUnique (d h w p z) (a : Written d w .firstBirth)
    (b : Match d h p) (c : Match d h z) : p = z := by
  have u := firstMoment d h p w a b
  have v := firstMoment d h z w a c
  have l := u.2.2 z.claim c.2.1
  have k := v.2.2 p.claim b.2.1
  rw [← v.2.1] at l
  rw [← u.2.1] at k
  have et : p.date = z.date := by
    cases Moment.total p.date z.date with
    | inl m => simp only [Moment.before_iff,Moment.through_iff] at m k; omega
    | inr m =>
      rcases m with yes | m
      · exact yes
      simp only [Moment.before_iff,Moment.through_iff] at m l
      omega
  obtain ⟨r,t,x⟩ := p
  obtain ⟨s,t',y⟩ := z
  change t = t' at et
  subst t'
  have er : r = s := u.1.trans v.1.symm
  rw [oneDate d h r s t x y b c,er]


def possible (d : Document) (h : History) := !(options d h).isEmpty

private theorem exists_mem {β : Type} (xs : List β) :
    (!xs.isEmpty) = true ↔ ∃ x, x ∈ xs := by
  cases xs with
  | nil => simp [List.isEmpty]
  | cons x xs => exact ⟨fun _ => ⟨x,.head _⟩,fun _ => rfl⟩

theorem possible_iff (d h) :
    possible d h = true ↔ ∃ p, Match d h p := by
  simp only [possible,← options_iff]
  exact exists_mem _


def trail (d : Document) (h : History) :=
  (queries d h).map fun p => (p,status (assess (view d h p.2) p.1))

theorem stop_iff (d h r x e) :
    ((r,x),Result.stop e) ∈ trail d h ↔
      Admissible d h r x ∧ Blocked (view d h x) r e := by
  have neg (i : Input) (l : Limit) :
      status (assess i l) = .stop e ↔ Blocked i l e := by
    rw [← assess_stop_iff]
    cases assess i l <;> simp [status,nextStep]
  rw [trail,List.mem_map]
  constructor
  · rintro ⟨p,m,g⟩
    obtain ⟨rfl,eq⟩ := Prod.mk.inj g
    exact ⟨(queries_iff ..).mp m,(neg ..).mp eq⟩
  rintro ⟨m,g⟩
  exact ⟨(r,x),(queries_iff ..).mpr m,congrArg (Prod.mk (r,x)) ((neg ..).mpr g)⟩




def settled : Result Unit → Bool
  | .stop (.ask _) | .stop (.fails .multiple) => false
  | _ => true

def clear (d : Document) (h : History) := (trail d h).all fun a => settled a.2

def Clear (d : Document) (h : History) :=
  ∀ r x, Admissible d h r x →
    (∀ g, ¬ Blocked (view d h x) r (.ask g)) ∧
    ¬ Blocked (view d h x) r (.fails .multiple)

theorem clear_iff (d h) : clear d h = true ↔ Clear d h := by
  rw [clear,List.all_eq_true]
  constructor
  · intro a r x m
    exact ⟨fun g b => Bool.noConfusion
        (a _ ((stop_iff ..).mpr ⟨m,show Blocked _ _ (.ask g) from b⟩)),
      fun b => Bool.noConfusion
        (a _ ((stop_iff ..).mpr ⟨m,show Blocked _ _ (.fails .multiple) from b⟩))⟩
  rintro a ⟨⟨r,x⟩,s⟩ m
  cases s with
  | ok => rfl
  | stop e =>
    obtain ⟨p,b⟩ := (stop_iff ..).mp m
    cases e with
    | outside => rfl
    | ask g => exact ((a r x p).1 g b).elim
    | fails f =>
      cases f <;> first | rfl | exact ((a r x p).2 b).elim

variable {α : Type}



def agree [DecidableEq α] (f : Pick → α) (xs : List Pick) : Option α :=
  match xs with
  | [] => none
  | p::ps => if ps.all (fun z => decide (f z = f p)) then some (f p) else none

theorem agree_iff [DecidableEq α] (f : Pick → α) (xs : List Pick) (y : α) :
    agree f xs = some y ↔ (∃ p, p ∈ xs) ∧ ∀ p ∈ xs, f p = y := by
  cases xs with
  | nil => simp [agree]
  | cons p ps =>
    simp only [agree]
    constructor
    · intro k
      split at k
      · rename_i h
        simp only [List.all_eq_true,decide_eq_true_eq] at h
        cases k
        refine ⟨⟨p,.head _⟩,?_⟩
        intro z m
        cases m with
        | head => rfl
        | tail _ a => exact h z a
      contradiction
    rintro ⟨_,a⟩
    have e := a p (.head _)
    have eq : ps.all (fun z => decide (f z = f p)) = true :=
      List.all_eq_true.mpr (fun z m => decide_eq_true ((a z (.tail _ m)).trans e.symm))
    rw [if_pos eq,e]

def decideOne [DecidableEq α] (d : Document) (h : History) (f : Pick → α) :=
  if clear d h then agree f (options d h) else none

def Determines (d : Document) (h : History) (f : Pick → α) (y : α) :=
  Clear d h ∧ (∃ p, Match d h p) ∧ ∀ p, Match d h p → f p = y

theorem decideOne_iff [DecidableEq α] (d h) (f : Pick → α) (y : α) :
    decideOne d h f = some y ↔ Determines d h f y := by
  simp only [decideOne,Determines,← clear_iff]
  cases clear d h <;> simp [agree_iff,options_iff]

def subject (d h) := decideOne d h Pick.claim
def atDate (p : Pick) := (p.date,p.claim)
def selection (d h) := decideOne d h atDate

theorem subject_iff (d h x) :
    subject d h = some x ↔ Determines d h Pick.claim x := decideOne_iff ..

theorem selection_iff (d h t x) :
    selection d h = some (t,x) ↔
      Clear d h ∧ (∃ r, Match d h ⟨r,t,x⟩) ∧
      ∀ p, Match d h p → p.date = t := by
  rw [selection,decideOne_iff]
  constructor
  · rintro ⟨k,⟨p,m⟩,all⟩
    obtain ⟨r,s,y⟩ := p
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (all _ m)
    exact ⟨k,⟨r,m⟩,fun z n => (Prod.mk.inj (all z n)).1⟩
  rintro ⟨k,⟨r,m⟩,all⟩
  refine ⟨k,⟨_,m⟩,?_⟩
  rintro ⟨s,u,y⟩ n
  have e : u = t := all _ n
  subst u
  exact Prod.ext rfl (oneDate d h s r t y x n m)

theorem first_iff (d h w t x) (text : Written d w .firstBirth) :
    selection d h = some (t,x) ↔ Clear d h ∧ Match d h ⟨.birth,t,x⟩ := by
  rw [selection_iff]
  constructor
  · rintro ⟨k,⟨r,m⟩,_⟩
    have e : r = .birth := (firstMoment _ _ _ _ text m).1
    subst r
    exact ⟨k,m⟩
  rintro ⟨k,m⟩
  exact ⟨k,⟨_,m⟩,fun p n => congrArg Pick.date (firstUnique _ _ _ p _ text n m)⟩



theorem transferDate (d h w p k) (text : Written d w .onTransfer)
    (gateEq : gate d.terms = some k) (m : Match d h p) :
    p.limit = .transfer ∧ p.date = maxTime p.claim.born (maxTime d.terms.agreed k) := by
  obtain ⟨_,_,_,_,_,v,c,t,_⟩ := m
  rw [← (singleText text v).2] at c
  have e : p.limit = .transfer := c
  rw [e] at t
  have self (a : Moment) : maxTime a a = a := by simp [maxTime]
  simp only [deadline,whenAt,view,gateEq,Option.map,self,Option.some.injEq] at t
  exact ⟨e,t.symm⟩

theorem commonGate_iff (d h w k x) (text : Written d w .onTransfer)
    (gateEq : gate d.terms = some k) (after : d.terms.agreed.through k = true)
    (all : ∀ y, InProject d h y → y.born.through k = true) :
    selection d h = some (k,x) ↔ Clear d h ∧ Match d h ⟨.transfer,k,x⟩ := by
  rw [selection_iff]
  constructor
  · rintro ⟨c,⟨r,m⟩,_⟩
    have er : r = .transfer := (transferDate _ _ _ _ _ text gateEq m).1
    subst r
    exact ⟨c,m⟩
  rintro ⟨c,m⟩
  refine ⟨c,⟨_,m⟩,?_⟩
  have later (u : Moment) (b : u.through k = true) : maxTime u k = k := by
    simp only [Moment.through,Bool.or_eq_true,beq_iff_eq] at b
    rcases b with rfl | early <;> simp_all only [maxTime,ite_self,if_true]
  intro p n
  rw [(transferDate _ _ _ _ _ text gateEq n).2,later _ after,later _ (all _ n.2.1)]



theorem fixedDay (d h w p) (text : Written d w .onWaitDay) (m : Match d h p) :
    p.limit = .transfer ∧ d.terms.waitUntil = some p.date ∧
      whenAt d.terms p.claim p.claim.born = some p.date := by
  obtain ⟨_,_,_,_,_,v,c,t,_⟩ := m
  rw [← (singleText text v).2] at c
  obtain ⟨r,k,e,a⟩ := c
  rw [r] at t
  have eq : k = p.date := Option.some.inj (a.symm.trans t)
  subst k
  exact ⟨r,e,a⟩

theorem fixedDay_iff (d h w t x) (text : Written d w .onWaitDay) :
    selection d h = some (t,x) ↔ Clear d h ∧ Match d h ⟨.transfer,t,x⟩ := by
  rw [selection_iff]
  constructor
  · rintro ⟨k,⟨r,m⟩,_⟩
    have e : r = .transfer := (fixedDay _ _ _ _ text m).1
    subst r
    exact ⟨k,m⟩
  rintro ⟨k,m⟩
  refine ⟨k,⟨_,m⟩,?_⟩
  intro p n
  exact Option.some.inj ((fixedDay _ _ _ _ text n).2.1.symm.trans (fixedDay _ _ _ _ text m).2.1)




theorem fromCell (d h w k c p) (text : Written d (.register w k) c)
    (m : Match d h p) :
    ∃ e, h.entry = some e ∧ e.fixed.through p.date = true ∧ pair p.claim = (w,e.number) := by
  obtain ⟨_,_,_,_,_,v,_,_,q,g,_,u⟩ := m
  rw [← (singleText text v).1] at g
  obtain ⟨e,b,t,rfl⟩ := g
  exact ⟨e,b.1,t,exactPair _ _ _ _ _ u⟩

theorem stockFacts (d h p) (m : Match d h p) :
    p.claim ∈ stock h.book.claims p.date ∧
    Many.Distinct ((stock h.book.claims p.date).map pair) := by
  obtain ⟨_,_,_,w,_,_,_,_,q,g,f,u⟩ := m
  have date := dateOf _ _ _ _ _ g
  rw [← date]
  exact ⟨(stock_iff ..).mpr ⟨f.2.1,u.2.2.1.2.1⟩,f.2.2.2.2.2.2.2.2.1⟩

theorem cellUnique (d h w k c p z) (text : Written d (.register w k) c)
    (m : Match d h p) (n : Match d h z) : p.claim = z.claim := by
  obtain ⟨e,a,_,px⟩ := fromCell _ _ _ _ _ _ text m
  obtain ⟨f,b,_,zx⟩ := fromCell _ _ _ _ _ _ text n
  cases Option.some.inj (a.symm.trans b)
  have byDate (i j : Pick) (u : Match d h i) (v : Match d h j)
      (same : pair i.claim = pair j.claim) (dt : i.date.through j.date = true) :
      i.claim = j.claim := by
    obtain ⟨inside,l⟩ := (stock_iff ..).mp (stockFacts _ _ _ u).1
    obtain ⟨member,ids⟩ := stockFacts _ _ _ v
    apply byPair ids _ member same
    exact (stock_iff ..).mpr ⟨inside,by simp only [Moment.through_iff] at l dt ⊢; omega⟩
  have same := px.trans zx.symm
  rcases Moment.total p.date z.date with l | l | l
  · exact byDate p z m n same (by simp [Moment.through,l])
  · exact byDate p z m n same (by simp [Moment.through,l])
  · exact (byDate z p n m same.symm (by simp [Moment.through,l])).symm

theorem selectedSubject (d h t x) (v : selection d h = some (t,x)) :
    subject d h = some x := by
  obtain ⟨k,m,a⟩ := (decideOne_iff d h atDate _).mp v
  exact (subject_iff ..).mpr ⟨k,m,fun z n => (Prod.mk.inj (a z n)).2⟩

theorem conflict (d h p z) (a : Match d h p) (b : Match d h z) (ne : p.claim ≠ z.claim) :
    subject d h = none ∧ selection d h = none := by
  have miss (x) (v : subject d h = some x) : False :=
    let e := ((subject_iff ..).mp v).2.2
    ne ((e p a).trans (e z b).symm)
  constructor
  · cases e : subject d h with
    | none => rfl
    | some x => exact (miss _ e).elim
  cases e : selection d h with
  | none => rfl
  | some p => exact (miss _ (selectedSubject _ _ _ _ e)).elim



def Suitable (d : Document) (cases : History → Prop) :=
  (∃ h, cases h) ∧ ∃ w c, Written d w c ∧
    ∀ h, cases h → ∃ x, Determines d h Pick.claim x

theorem suitable_iff (d : Document) (cases : History → Prop) :
    Suitable d cases ↔ (∃ h, cases h) ∧ ∀ h, cases h → ∃ x, subject d h = some x := by
  simp only [subject_iff]
  constructor
  · rintro ⟨n,_,_,_,a⟩
    exact ⟨n,a⟩
  rintro ⟨⟨h,m⟩,a⟩
  obtain ⟨_,_,⟨_,_,_,_,w,c,s,_⟩,_⟩ := a h m
  exact ⟨⟨h,m⟩,w,c,s,a⟩

def suitable (d : Document) (hs : List History) :=
  !hs.isEmpty && hs.all fun h => (subject d h).isSome

theorem family_iff (d hs) :
    suitable d hs = true ↔ Suitable d (fun h => h ∈ hs) := by
  rw [suitable,suitable_iff,Bool.and_eq_true,List.all_eq_true]
  have ok (h) : (subject d h).isSome = true ↔ ∃ x, subject d h = some x := by
    cases subject d h <;> simp
  simp only [ok,exists_mem]

end Dogma.Cession.Prospect.FutureDescription.Whole
