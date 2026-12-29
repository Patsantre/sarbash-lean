import Dogma.FormerFull



set_option autoImplicit false
namespace Dogma.Cession.Mail.WithoutLetter.Common.FormerFull
open Original

def tick (t : Moment) : Moment := ⟨t.day,t.pos+1⟩
def grid (a : Moment) : List Moment → List Moment
  | [] => [a]
  | x::xs => x :: tick x :: grid a xs

private theorem rounded (a d : Moment) (ts : List Moment) (ad : a.through d = true) :
    ∃ e ∈ grid a ts, a.through e = true ∧ e.through d = true ∧
      ∀ t ∈ ts, d.through t = e.through t ∧ d.earlier t = e.earlier t := by
  have aux : ∃ e ∈ grid a ts, a.through e = true ∧ e.through d = true ∧
      ∀ t ∈ ts, (t.through d = true → t.through e = true) ∧
        (t.earlier d = true → t.earlier e = true) := by
    induction ts with
    | nil => exact ⟨a,.head _,by simp [Moment.through],ad,by simp⟩
    | cons x xs ih =>
      obtain ⟨e,mem,lo,hi,g⟩ := ih
      have inc : e ∈ grid a (x::xs) := .tail _ (.tail _ mem)
      have step (u : Moment) (j : u ∈ grid a (x::xs)) (l : e.through u = true)
          (k : u.through d = true)
          (one : (x.through d = true → x.through u = true) ∧
            (x.earlier d = true → x.earlier u = true)) :
          ∃ z ∈ grid a (x::xs), a.through z = true ∧ z.through d = true ∧
            ∀ t ∈ x::xs, (t.through d = true → t.through z = true) ∧
              (t.earlier d = true → t.earlier z = true) := by
        refine ⟨u,j,?_,k,?_⟩
        · simp only [Moment.through_iff] at lo l ⊢; omega
        intro t i
        rcases List.mem_cons.mp i with rfl|i
        · exact one
        have w := g t i
        simp only [Moment.through_iff,Moment.before_iff] at l w ⊢
        omega
      by_cases k : x.earlier e = true
      · exact step e inc (by simp [Moment.through]) hi
          ⟨fun _ => by simp [Moment.through,k],fun _ => k⟩
      by_cases f : x.earlier d = true
      · refine step (tick x) (by simp [grid]) ?_ ?_ ⟨fun _ => ?_,fun _ => ?_⟩
        all_goals simp only [tick,Moment.through_iff,Moment.before_iff,true_and] at k f ⊢ <;> omega
      by_cases h : x.through d = true
      · refine step x (by simp [grid]) ?_ ?_ ⟨fun _ => by simp [Moment.through],fun u => (f u).elim⟩
        all_goals simp only [Moment.through_iff,Moment.before_iff] at hi f h ⊢ <;> omega
      exact step e inc (by simp [Moment.through]) hi
        ⟨fun w => (h w).elim,fun w => (f w).elim⟩
  obtain ⟨e,j,lo,hi,g⟩ := aux
  refine ⟨e,j,lo,hi,fun t i => ?_⟩
  have w := g t i
  rw [Bool.eq_iff_iff,Bool.eq_iff_iff (a:=d.earlier t)]
  simp only [Moment.through_iff,Moment.before_iff] at hi w ⊢
  omega

def Arrived (v : Reading) (m : Move) (l : Letter) (d : Moment) :=
  Concerns v m l ∧ l.reached = some d ∧ l.sent.through d = true

private theorem earliest (v m) (ls : List Letter) (t : Moment)
    (h : ∃ l ∈ ls, Effective v m t l) :
    ∃ d, (∃ l ∈ ls, Arrived v m l d) ∧ d.through t = true ∧
      ∀ l ∈ ls, ∀ u, Arrived v m l u → u.through t = true → d.through u = true := by
  induction ls with
  | nil => simp at h
  | cons y ys ih =>
    by_cases tail : ∃ l ∈ ys, Effective v m t l
    · obtain ⟨d,⟨l,i,j⟩,a,k⟩ := ih tail
      by_cases f : Effective v m t y
      · obtain ⟨b,e,r,s,w⟩ := f
        by_cases le : e.through d = true
        · refine ⟨e,⟨y,.head _,b,r,s⟩,w,?_⟩
          intro z u x g q
          rcases List.mem_cons.mp u with rfl|u
          · cases Option.some.inj (r.symm.trans g.2.1); simp [Moment.through]
          have p := k z u x g q
          simp only [Moment.through_iff] at le p ⊢; omega
        refine ⟨d,⟨l,.tail _ i,j⟩,a,?_⟩
        intro z u x g q
        rcases List.mem_cons.mp u with rfl|u
        · cases Option.some.inj (r.symm.trans g.2.1)
          simp only [Moment.through_iff] at le ⊢; omega
        exact k z u x g q
      refine ⟨d,⟨l,.tail _ i,j⟩,a,?_⟩
      intro z u x g q
      rcases List.mem_cons.mp u with rfl|u
      · exact (f ⟨g.1,x,g.2.1,g.2.2,q⟩).elim
      exact k z u x g q
    obtain ⟨l,i,f⟩ := h
    rcases List.mem_cons.mp i with rfl|i
    · obtain ⟨b,d,r,s,w⟩ := f
      refine ⟨d,⟨l,.head _,b,r,s⟩,w,?_⟩
      intro z u x g q
      rcases List.mem_cons.mp u with rfl|u
      · cases Option.some.inj (r.symm.trans g.2.1); simp [Moment.through]
      exact (tail ⟨z,u,g.1,x,g.2.1,g.2.2,q⟩).elim
    exact (tail ⟨l,i,f⟩).elim

theorem signal {q m b} (h : seen b q.date m = true) :
    ∃ e ∈ grid m.date (points q), m.date.through e = true ∧ e.through q.date = true ∧
      ∀ t ∈ points q, seen b t m = e.through t ∧ priorDelivery b t m = e.earlier t := by
  obtain ⟨d,⟨l,i,c,r,s⟩,w,k⟩ := earliest _ _ _ _ ((notified ..).mp h)
  have a := c.2.2.2.2.2.2
  have ad : m.date.through d = true := by
    simp only [Moment.through_iff] at a s ⊢; omega
  obtain ⟨e,j,lo,_,g⟩ := rounded m.date d (points q) ad
  refine ⟨e,j,lo,by rw [← (g _ (.head _)).1]; exact w,?_⟩
  intro t u
  have x := through u
  have minTime (z) (y : z ∈ b.letters) (f : Moment) (memb : Arrived b.view m z f)
      (ft : f.through t = true) : d.through f = true := by
    apply k z y f memb
    simp only [Moment.through_iff] at x ft ⊢; omega
  rw [← (g t u).1,← (g t u).2]
  constructor
  · rw [Bool.eq_iff_iff,notified]
    refine ⟨?_,fun v => ⟨l,i,c,d,r,s,v⟩⟩
    rintro ⟨z,y,b',f,p,j',v⟩
    have early := minTime z y f ⟨b',p,j'⟩ v
    simp only [Moment.through_iff] at early v ⊢; omega
  · rw [Bool.eq_iff_iff]
    change Fiction.priorLetter b t m = true ↔ _
    rw [Fiction.prior_iff]
    refine ⟨?_,fun v => ⟨l,i,c,d,r,s,v⟩⟩
    rintro ⟨z,y,b',f,p,j',v⟩
    have early := minTime z y f ⟨b',p,j'⟩ (by simp [Moment.through,v])
    simp only [Moment.through_iff,Moment.before_iff] at early v ⊢; omega

def message (m : Move) (who : Person) (d : Moment) : Letter :=
  ⟨m,who,m.debtor,m.next,true,true,m.date,some d⟩

def put (b : Box) (m : Move) (who : Person) (d : Moment) :=
  {b with letters := message m who d :: b.letters}

def exhibit (b : Box) (m : Move) (t : Moment) :=
  {b with evidence := ⟨m,m.debtor,m.old,.contract,true,t⟩ :: b.evidence}

def inboxes (q : Case) (m : Move) :=
  q.mail :: ((grid m.date (points q)).filter (fun d =>
    m.date.through d && d.through q.date)).bind fun d =>
      [put q.mail m m.old d,put q.mail m m.next d]

def boxes (q : Case) (m : Move) :=
  if q.inventory = .yes then [q.mail]
  else (inboxes q m).bind fun b => [b,exhibit b m q.date]

theorem put_ok {q m d} (h : Facts q m) (op : q.inventory ≠ .yes)
    (u : m.date.through d = true) (who) :
    Completion q m (put q.mail m who d) := by
  refine ⟨rfl,fun _ a => .tail _ a,fun _ a => a,?_,fun f => (op f).elim⟩
  intro l i a e j f
  rcases List.mem_cons.mp i with rfl|i
  · cases Option.some.inj j; exact u
  exact h.2.2.1 l i a e j f

theorem inbox_ok {q m} (h : Facts q m) (op : q.inventory ≠ .yes) {b}
    (i : b ∈ inboxes q m) : Completion q m b := by
  rcases List.mem_cons.mp i with rfl|i
  · exact Original.first h.2.2.1
  obtain ⟨d,g,w⟩ := Joint.collect.mp i
  have time := (Bool.and_eq_true ..).mp (List.mem_filter.mp g).2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at w
  rcases w with rfl|rfl <;> exact put_ok h op time.1 _

theorem boxes_ok {q m b} (h : Facts q m) (i : b ∈ boxes q m) : Completion q m b := by
  unfold boxes at i
  split at i
  · simp at i; subst b; exact Original.first h.2.2.1
  next op =>
    obtain ⟨c,l,w⟩ := Joint.collect.mp i
    have ok := inbox_ok h op l
    simp only [List.mem_cons,List.not_mem_nil,or_false] at w
    rcases w with rfl|rfl
    · exact ok
    exact ⟨ok.1,ok.2.1,fun p i => .tail _ (ok.2.2.1 p i),ok.2.2.2.1,fun u => (op u).elim⟩



theorem inherited {q m b} (g : Completion q m b) (t) :
    (seen q.mail t m = true → seen b t m = true) ∧
    (priorDelivery q.mail t m = true → priorDelivery b t m = true) := by
  constructor
  · rw [notified,notified]
    rintro ⟨l,i,h⟩
    exact ⟨l,g.2.1 l i,by rw [g.1]; exact h⟩
  · simp only [priorDelivery,List.any_eq_true]
    rintro ⟨l,i,h⟩
    exact ⟨l,g.2.1 l i,by rw [g.1]; exact h⟩

theorem put_seen (b : Box) (m : Move) (who : Person) (e t : Moment)
    (p : who = m.old ∨ who = m.next) (l : m.date.through e = true) :
    seen (put b m who e) t m = (e.through t || seen b t m) ∧
    priorDelivery (put b m who e) t m = (e.earlier t || priorDelivery b t m) ∧
    Demand.old (put b m who e) t m = (e.through t && who == m.old || Demand.old b t m) := by
  have eff : effective b.view m t (message m who e) = e.through t := by
    rcases p with rfl|rfl <;> simp [effective,related,message,Option.any,l,Moment.through] <;>
      simp_all [Moment.through]
  have lt : (e.through t && (some e != some t)) = e.earlier t := by
    by_cases a : e = t
    · subst e; simp [Moment.earlier]
    have u : (e == t) = false := Bool.eq_false_iff.mpr (fun w => a (eq_of_beq w))
    have v : (some e != some t) = true := (bne_iff_ne ..).mpr (by simp [a])
    simp [Moment.through,u,v]
  simp only [seen,put,priorDelivery,Demand.old,List.any_cons,eff]
  exact ⟨trivial,by rw [← lt]; rfl,rfl⟩

private theorem mails {q m b} (h : Facts q m) (g : Completion q m b) :
    ∃ c ∈ inboxes q m, c.evidence = q.mail.evidence ∧
      (∀ t ∈ points q, seen b t m = seen c t m ∧
        priorDelivery b t m = priorDelivery c t m) ∧ Demand.old b q.date m = Demand.old c q.date m := by
  by_cases yes : seen b q.date m = true
  · obtain ⟨e,i,l,w,a⟩ := signal (q:=q) yes
    let who := if Demand.old b q.date m then m.old else m.next
    have sender : who = m.old ∨ who = m.next := by dsimp only [who]; split <;> simp
    have incl : put q.mail m who e ∈ inboxes q m := by
      apply List.mem_cons.mpr
      right
      refine Joint.collect.mpr ⟨e,List.mem_filter.mpr ⟨i,by simp [l,w]⟩,?_⟩
      rcases sender with f|f <;> simp [f]
    refine ⟨_,incl,rfl,?_,?_⟩
    · intro t v
      obtain ⟨r,s,_⟩ := put_seen q.mail m who e t sender l
      rw [r,s,← (a t v).1,← (a t v).2]
      obtain ⟨x,y⟩ := inherited g t
      constructor <;> rw [Bool.eq_iff_iff,Bool.or_eq_true] <;> exact
        ⟨Or.inl,fun z => z.elim id (by assumption)⟩
    · rw [(put_seen q.mail m who e q.date sender l).2.2,w]
      have mono : Demand.old q.mail q.date m = true → Demand.old b q.date m = true := by
        rw [Demand.old_iff,Demand.old_iff]; exact Original.original g
      have diff := (active h).2.1.2.2.2.2.1.symm
      cases v : Demand.old b q.date m <;> simp [who,v,diff] at mono ⊢
      exact mono
  have silent (t) (u : t ∈ points q) : seen b t m ≠ true := by
    intro z
    obtain ⟨y,j,c,d,r,s,f⟩ := (notified ..).mp z
    refine yes ((notified ..).mpr ⟨y,j,c,d,r,s,?_⟩)
    have k := through u
    simp only [Moment.through_iff] at f k ⊢; omega
  refine ⟨q.mail,.head _,rfl,?_,?_⟩
  · intro t u
    have z := silent t u
    have n := mt (inherited g t).1 z
    have noPrior (v : Box) (x : seen v t m ≠ true) : priorDelivery v t m = false :=
      Bool.eq_false_iff.mpr (mt (Outcomes.itself v t m).1 x)
    exact ⟨(Bool.eq_false_iff.mpr z).trans (Bool.eq_false_iff.mpr n).symm,
      (noPrior b z).trans (noPrior q.mail n).symm⟩
  · have noOld (v : Box) (x : seen v q.date m ≠ true) : Demand.old v q.date m = false := by
      apply Bool.eq_false_iff.mpr
      intro k
      obtain ⟨y,j,c,_⟩ := (Demand.old_iff ..).mp k
      exact x ((notified ..).mpr ⟨y,j,c⟩)
    exact (noOld b yes).trans (noOld q.mail (mt (inherited g q.date).1 yes)).symm

theorem represented {q m b} (h : Facts q m) (g : Completion q m b) :
    ∃ c ∈ boxes q m, Same q m b c := by
  unfold boxes
  split
  · next closed =>
      rw [g.2.2.2.2 closed]
      exact ⟨_,.head _,fun _ _ => rfl,fun _ _ => rfl,rfl,rfl⟩
  obtain ⟨c,i,f,a,o⟩ := mails h g
  by_cases sh : b.evidence.any (adequate m q.date) = true
  · refine ⟨exhibit c m q.date,Joint.collect.mpr ⟨c,i,.tail _ (.head _)⟩,
      fun t j => (a t j).1,fun t j => (a t j).2,o,?_⟩
    rw [sh]
    apply Eq.symm
    apply (Demand.shown_iff ..).mpr
    exact ⟨_,.head _,rfl,rfl,.inr rfl,rfl,(active h).1,by simp [Moment.through]⟩
  refine ⟨c,Joint.collect.mpr ⟨c,i,.head _⟩,fun t j => (a t j).1,fun t j => (a t j).2,o,?_⟩
  rw [f,Bool.eq_iff_iff]
  refine ⟨fun u => (sh u).elim,?_⟩
  intro y
  obtain ⟨p,j,k⟩ := List.any_eq_true.mp y
  exact List.any_eq_true.mpr ⟨p,g.2.2.1 p j,k⟩

end Dogma.Cession.Mail.WithoutLetter.Common.FormerFull
