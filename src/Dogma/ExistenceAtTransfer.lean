import Dogma.ExistenceAtLedger
import Dogma.AuthorityThen

set_option autoImplicit false
namespace Dogma.Cession.ExistenceAt
open Prospect





structure Grant where
  doc : Holder.Document.Draft
  roll : AuthorityThen.Roll

def named (q : Query) (x : Sale) : Right :=
  {x.right with b := replace x.right.b .creditor q.terms.seller}

def power (q : Query) (x : Sale) (g : Grant) : Option Bool :=
  if g.doc.m == move q.terms x q.point && g.doc.right == named q x then
    AuthorityThen.power g.doc g.roll q.seen else none

def Scoped (q : Query) (x : Sale) (g : Grant) :=
  g.doc.m = move q.terms x q.point ∧ g.doc.right = named q x ∧
  AuthorityThen.Covers g.doc g.roll q.seen

def Active (q : Query) (g : Grant) := ∃ w ∈ g.roll.windows, AuthorityThen.Live w q.point

theorem power_iff (q x g) (p : Bool) :
    power q x g = some p ↔ Scoped q x g ∧ (Active q g ↔ p = true) := by
  unfold power
  split
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    have same : AuthorityThen.Active g.doc g.roll ↔ Active q g := by
      unfold AuthorityThen.Active
      rw [h.1]; rfl
    cases p <;> simp [Scoped,h.1,h.2,AuthorityThen.power_iff,AuthorityThen.lack_iff,same]
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨(fun e => by cases e),fun e => (h ⟨e.1.1,e.1.2.1⟩).elim⟩

theorem power_unknown (q x g) : power q x g = none ↔ ¬ Scoped q x g := by
  unfold power
  simp only [Bool.and_eq_true,beq_iff_eq]
  split
  · rename_i h
    simp [AuthorityThen.unknown_iff,Scoped,h.1,h.2]
  · rename_i h
    exact ⟨fun _ e => h ⟨e.1,e.2.1⟩,fun _ => rfl⟩



def Window (a : Agreement) (x : Sale) (t : Moment) :=
  Available a x x.born t ∧ ∀ u, Available a x x.born u → t.through u = true

theorem window_iff (a x t) : whenAt a x x.born = some t ↔ Window a x t := by
  unfold Window
  simp only [← available_iff]
  cases h : whenAt a x x.born with
  | none => simp [Option.any]
  | some d =>
    simp only [Option.any,Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨by simp [Moment.through],fun _ e => e⟩
    rintro ⟨a1,b1⟩
    have c := b1 d (by simp [Moment.through])
    cases d; cases t
    simp only [Moment.through_iff,Moment.mk.injEq] at a1 c ⊢
    omega

theorem future (a : Agreement) (x : Sale) (t : Moment)
    (after : a.agreed.earlier x.born = true)
    (law : a.special = .ordinary) (now : a.waitUntil = none) :
    Window a x t ↔ t = x.born := by
  rw [← window_iff,immediately a x (by simp [Moment.through,after]) law now]
  simp [eq_comm]

theorem existing (a : Agreement) (x : Sale) (t : Moment)
    (born : x.born.through a.agreed = true)
    (law : a.special = .ordinary) (now : a.waitUntil = none) :
    Window a x t ↔ t = a.agreed := by
  have h : Window a x a.agreed :=
    ⟨⟨born,born,by simp [Moment.through],a.agreed,by simp [gate,law,now],
      by simp [Moment.through]⟩, fun _ e => e.2.2.1⟩
  rw [← window_iff,(window_iff ..).mpr h]; simp [eq_comm]

theorem deferred (a : Agreement) (x : Sale) (t d : Moment)
    (born : x.born.through d = true) (start : a.agreed.through d = true)
    (law : a.special = .ordinary) (later : a.waitUntil = some d) :
    Window a x t ↔ t = d := by
  have h : Window a x d := by
    refine ⟨⟨born,born,start,d,by simp [gate,law,later],by simp [Moment.through]⟩,?_⟩
    rintro u ⟨_,_,_,k,p,g⟩
    simp [gate,law,later] at p
    exact p.symm ▸ g
  rw [← window_iff,(window_iff ..).mpr h]; simp [eq_comm]

inductive Answer where
  | unknown
  | absent
  | holder (who : Person)
  | outside (scheduled : Moment)
  | denied
  | sent (after : Mail.State)
  deriving DecidableEq, Repr

def advance (q : Query) (g : Grant) (x : Sale) (s : Mail.State) : Answer :=
  if s.current.b.units = 0 then .absent
  else if s.current.b.creditor ≠ q.terms.seller then .holder s.current.b.creditor
  else match whenAt q.terms x x.born with
    | none => .unknown
    | some t =>
      if t ≠ q.point then .outside t else
        match power q x g with
        | none => .unknown
        | some false => .denied
        | some true => .sent (TermsAt.successor s (move q.terms x q.point))

def transfer (q : Query) (b : Book) (g : Grant) : Answer :=
  match observe q b with
  | none => .unknown
  | some (.account x s) => advance q g x s
  | some _ => .absent

def Held (q : Query) (b : Book) (x : Sale) (s : Mail.State) :=
  Accounted q b x s ∧ 0 < s.current.b.units ∧ s.current.b.creditor = q.terms.seller

def Ready (q : Query) (b : Book) (g : Grant) (x : Sale) (s : Mail.State) :=
  Held q b x s ∧ Window q.terms x q.point ∧ Scoped q x g



def Sent (q : Query) (b : Book) (g : Grant) (z : Mail.State) :=
  ∃ x s, Ready q b g x s ∧ Active q g ∧
    z = TermsAt.successor s (move q.terms x q.point)

theorem nonempty (q b g a) (pos : a ≠ Answer.absent) (certain : a ≠ Answer.unknown) :
    transfer q b g = a ↔ ∃ x s, Accounted q b x s ∧ advance q g x s = a := by
  constructor
  · unfold transfer
    split
    · exact fun e => (certain e.symm).elim
    · rename_i x s h
      exact fun e => ⟨x,s,(observe_iff ..).mp h,e⟩
    exact fun e => (pos e.symm).elim
  rintro ⟨x,s,h,e⟩
  rw [transfer,(observe_iff q b (.account x s)).mpr h]
  exact e

theorem absent_iff (q b g) : transfer q b g = .absent ↔ amount q b = some 0 := by
  cases h : observe q b with
  | none => simp [transfer,amount,h]
  | some v =>
    cases v with
    | account x s =>
      simp only [transfer,amount,h,Option.map,Functor.map,View.units]
      by_cases k : s.current.b.units = 0
      · simp [advance,k]
      cases w : whenAt q.terms x x.born <;> cases p : power q x g <;>
        simp [advance,k,w,p] <;> (repeat' split) <;> simp_all
    | _ => simp [transfer,amount,h,View.units]

theorem holder_iff (q b g p) : transfer q b g = .holder p ↔
    ∃ x s, Accounted q b x s ∧ 0 < s.current.b.units ∧
      s.current.b.creditor = p ∧ p ≠ q.terms.seller := by
  rw [nonempty _ _ _ _ (by simp) (by simp)]
  apply exists_congr; intro x
  apply exists_congr; intro s
  apply and_congr_right; intro _
  unfold advance
  split
  · simp_all
  split
  · rename_i h
    simp [Nat.pos_iff_ne_zero, *]
    exact fun e => e ▸ h
  (repeat' split) <;> simp_all

theorem outside_iff (q b g t) : transfer q b g = .outside t ↔
    ∃ x s, Held q b x s ∧ Window q.terms x t ∧ t ≠ q.point := by
  rw [nonempty _ _ _ _ (by simp) (by simp)]
  simp only [Held,← window_iff,and_assoc]
  apply exists_congr; intro x
  apply exists_congr; intro s
  apply and_congr_right; intro _
  unfold advance
  (repeat' split) <;> simp_all [Nat.pos_iff_ne_zero]
  intro e; subst t; assumption

theorem denied_iff (q b g) : transfer q b g = .denied ↔
    ∃ x s, Ready q b g x s ∧ ¬ Active q g := by
  rw [nonempty _ _ _ _ (by simp) (by simp)]
  have np (x) : power q x g = some false ↔ Scoped q x g ∧ ¬ Active q g := by
    simp [power_iff]
  simp only [Ready,Held,← window_iff,and_assoc,← np]
  apply exists_congr; intro x
  apply exists_congr; intro s
  apply and_congr_right; intro _
  unfold advance
  (repeat' split) <;> simp_all [Nat.pos_iff_ne_zero]

theorem sent_iff (q b g z) : transfer q b g = .sent z ↔ Sent q b g z := by
  rw [nonempty _ _ _ _ (by simp) (by simp)]
  have yes (x) : power q x g = some true ↔ Scoped q x g ∧ Active q g := by
    simp [power_iff]
  simp only [Sent,Ready,Held,← window_iff,and_assoc]
  apply exists_congr; intro x
  apply exists_congr; intro s
  apply and_congr_right; intro _
  rw [← and_assoc (a := Scoped q x g),← yes]
  unfold advance
  clear yes
  (repeat' split) <;> simp_all [Nat.pos_iff_ne_zero]
  exact eq_comm

theorem possible (q b g) : (∃ z, transfer q b g = .sent z) ↔
    ∃ x s, Ready q b g x s ∧ Active q g := by
  simp only [sent_iff,Sent]
  constructor
  · rintro ⟨_,x,s,h,k,_⟩; exact ⟨x,s,h,k⟩
  rintro ⟨x,s,h,k⟩; exact ⟨_,x,s,h,k,rfl⟩

theorem transfer_unknown (q b g) : transfer q b g = .unknown ↔
    (¬ ∃ v, Explains q b v) ∨
    ∃ x s, Held q b x s ∧ (gate q.terms = none ∨
      Window q.terms x q.point ∧ ¬ Scoped q x g) := by
  rw [← unknown_iff]
  have test (x s) : advance q g x s = .unknown ↔
      0 < s.current.b.units ∧ s.current.b.creditor = q.terms.seller ∧
        (gate q.terms = none ∨ Window q.terms x q.point ∧ ¬ Scoped q x g) := by
    have never : gate q.terms = none ↔ whenAt q.terms x x.born = none := by
      cases h : gate q.terms <;> simp [whenAt,h]
    rw [never,← window_iff,← power_unknown]
    unfold advance
    (repeat' split) <;> simp_all [Nat.pos_iff_ne_zero]
  constructor
  · intro h
    unfold transfer at h
    split at h
    · exact .inl (by assumption)
    · rename_i x s f
      obtain ⟨p,e,k⟩ := (test x s).mp h
      exact .inr ⟨x,s,⟨(observe_iff ..).mp f,p,e⟩,k⟩
    contradiction
  rintro (h|⟨x,s,⟨f,p,e⟩,k⟩)
  · rw [transfer,h]
  rw [transfer,(observe_iff q b (.account x s)).mpr f]
  exact (test x s).mpr ⟨p,e,k⟩

theorem noTie (q b g e) (mem : e ∈ entries q b) (tie : e.time = q.point) :
    observe q b = none ∧ transfer q b g = .unknown := by
  have bad (x s) (r : Record q b x s) : False := by
    have a := (r.2.2.2.2.2.2.2.1 e mem).2.2
    simp [tie,Moment.earlier] at a
  have no : ¬ ∃ v, Explains q b v := by
    rintro ⟨v,h⟩
    cases v with
    | unborn =>
      have empty : entries q b = [] := h.2.2.1
      simp [empty] at mem
    | ended _ => obtain ⟨x,s,r,_⟩ := h; exact bad x s r
    | account x s => exact bad x s h.1
  exact ⟨(unknown_iff ..).mpr no,(transfer_unknown ..).mpr (.inl no)⟩


theorem unchanged {box start es finish} (h : Mail.History box start es finish) :
    finish.current = {start.current with b := {start.current.b with
      creditor := finish.current.b.creditor, units := finish.current.b.units}} := by
  induction h with
  | empty => rfl
  | add a u z e tail ok _ ih =>
    rw [ih]
    unfold Mail.next at ok
    split at ok
    · contradiction
    cases t : e.what with
    | pay p =>
      simp only [t] at ok
      split at ok
      · contradiction
      cases ok; rfl
    | pass m c permit =>
      simp only [t] at ok
      split at ok
      · obtain ⟨part,ch,_,rfl⟩ := (Mail.step_iff ..).mp ok
        obtain ⟨_,_,_,_,_,_,_,_,_,acq,_⟩ := ch
        simp only [acq]
      contradiction


theorem step {q b g x s} (f : Ready q b g x s) :
    Mail.transfer s (move q.terms x q.point)
      (.agreement ⟨q.terms.seller,q.terms.buyer,true,true,s.current.b.units⟩) true =
    some (TermsAt.successor s (move q.terms x q.point)) := by
  obtain ⟨⟨⟨r,_⟩,n,who⟩,_,m,d,k⟩ := f
  have ident := k.1
  rw [m,d] at ident
  have keep := unchanged r.2.2.2.2.2.2.2.2
  have right : Matches s.current (move q.terms x q.point) := by
    rw [keep,who]; exact ident
  have ordinary : s.current.char = .ordinary := by rw [keep]; exact r.2.2.1
  have time : q.point.through q.point = true := by simp [Moment.through]
  apply (Mail.step_iff ..).mpr
  refine ⟨splitAt s.current (move q.terms x q.point) s.current.b.units,
    ⟨⟨_,rfl,time,time⟩,time,right,n,ordinary,⟨rfl,rfl,rfl,rfl⟩,?_,rfl,?_⟩,
    Nat.sub_self _,rfl⟩
  · simpa only [count,Nat.min_self] using n
  simp only [count,Nat.min_self,← split_iff]

theorem carries {q b g z} (sent : transfer q b g = .sent z) :
    ∃ x s, Record q b x s ∧ x.born.through q.point = true ∧
      TermsAt.identify z.current = q.target ∧ z.current.b.creditor = q.terms.buyer ∧
      z.current.b.units = s.current.b.units ∧ 0 < z.current.b.units ∧
      z.current.b.units + s.toHolder + s.toOthers = x.right.b.units ∧
      z.history = s.history ++ [move q.terms x q.point] ∧
      g.roll.who = s.current.b.creditor ∧ TermsAt.identify g.roll.right = q.target ∧
      (∃ w ∈ g.roll.windows, AuthorityThen.Live w q.point) := by
  obtain ⟨x,s,⟨⟨⟨r,_⟩,n,who⟩,_,m,d,k⟩,live,rfl⟩ := (sent_iff ..).mp sent
  obtain ⟨_,date,addr⟩ := origin r
  refine ⟨x,s,r,date,?_,rfl,rfl,n,(balance r).1,rfl,?_,?_,live⟩
  · change TermsAt.identify s.current = _
    rw [unchanged r.2.2.2.2.2.2.2.2]
    exact addr
  · rw [k.2.2.1,m,who]; rfl
  rw [k.2.1,d]; exact addr



def revoke (g : Grant) (w : AuthorityThen.Window) (d : Moment) :=
  {g with roll := {g.roll with windows := [{w with withdrawn := some d}]}}

theorem withdrawal (q b g x s w d)
    (h : Ready q b (revoke g w d) x s) (start : w.since.through q.point = true)
    (last : ∀ u, w.last = some u → q.point.through u = true) :
    (∃ z, transfer q b (revoke g w d) = .sent z) ↔ q.point.earlier d = true := by
  rw [possible]
  constructor
  · rintro ⟨_,_,_,v,i,k⟩
    have e : v = {w with withdrawn := some d} := by simpa [revoke] using i
    subst v; exact k.2.2 d rfl
  intro ok
  exact ⟨x,s,h,_,List.mem_cons_self ..,start,last,fun _ eq => (Option.some.inj eq) ▸ ok⟩



theorem onFacts {q b x s} (f : Accounted q b x s) (g : Grant) :
    (∃ z, transfer q b g = .sent z) ↔
    s.toHolder + s.toOthers < x.right.b.units ∧ s.current.b.creditor = q.terms.seller ∧
    Window q.terms x q.point ∧ Scoped q x g ∧ Active q g := by
  have sum := (balance f.1).1
  rw [possible]
  constructor
  · rintro ⟨y,r,⟨⟨e,n,who⟩,date,m⟩,a⟩
    have eq := Option.some.inj (((observe_iff _ _ (.account y r)).mpr e).symm.trans
      ((observe_iff _ _ (.account x s)).mpr f))
    cases eq
    exact ⟨by omega,who,date,m,a⟩
  rintro ⟨u,who,date,m,a⟩
  exact ⟨x,s,⟨⟨f,by omega,who⟩,date,m⟩,a⟩



def signing (q : Query) := {q with point := q.terms.agreed}

theorem notAtSigning {q b x s} (f : Accounted q b x s)
    (later : q.terms.agreed.earlier x.born = true) :
    observe (signing q) b = some .unborn := by
  have limit := (origin f.1).2.1
  have before (t : Moment) (a : t.through (signing q).point = true) :
      t.through q.point = true ∧ x.born.earlier t ≠ true ∧ t ≠ x.born := by
    change t.through q.terms.agreed = true at a
    simp only [Moment.through_iff,Moment.before_iff] at a later limit ⊢
    refine ⟨by omega,by intro eq; rw [Moment.before_iff] at eq; omega,?_⟩
    intro e
    rw [e] at a; omega
  obtain ⟨d,k,l,u⟩ := f.1.1
  apply (observe_iff ..).mpr
  refine ⟨⟨d,k,?_,u⟩,?_,?_,?_⟩
  · change q.terms.agreed.through d = true
    simp only [Moment.through_iff,Moment.before_iff] at later limit l ⊢
    omega
  · cases h : births (signing q) b with
    | nil => rfl
    | cons y ys =>
      obtain ⟨i,t,j⟩ := (birth_iff ..).mp (show y ∈ births (signing q) b by rw [h];simp)
      have m := (birth_iff q b y).mpr ⟨i,(before _ t).1,j⟩
      have eq : y = x := by simpa [f.1.2.1] using m
      exact ((before _ t).2.2 (congrArg Sale.born eq)).elim
  · cases h : entries (signing q) b with
    | nil => rfl
    | cons e es =>
      obtain ⟨i,r,j,p,t⟩ := (entry_iff ..).mp (show e ∈ entries (signing q) b by rw [h];simp)
      have m := (entry_iff q b e).mpr ⟨i,r,j,p,(before _ t).1⟩
      exact ((before _ t).2.1 (f.1.2.2.2.2.2.2.2.1 _ m).2.1).elim
  cases h : stops (signing q) b with
  | nil => rfl
  | cons d ds =>
    obtain ⟨i,t⟩ := (stop_iff ..).mp (show d ∈ stops (signing q) b by rw [h];simp)
    have m := (stop_iff q b d).mpr ⟨i,(before _ t).1⟩
    simp [f.2] at m

theorem futurePass {q b x s} (f : Accounted q b x s) (g : Grant)
    (later : q.terms.agreed.earlier x.born = true)
    (law : q.terms.special = .ordinary) (now : q.terms.waitUntil = none) :
    observe (signing q) b = some .unborn ∧
    ((∃ z, transfer q b g = .sent z) ↔
      s.toHolder + s.toOthers < x.right.b.units ∧ s.current.b.creditor = q.terms.seller ∧
      q.point = x.born ∧ Scoped q x g ∧ Active q g) := by
  refine ⟨notAtSigning f later,?_⟩
  rw [onFacts f, future _ _ _ later law now]

end Dogma.Cession.ExistenceAt
