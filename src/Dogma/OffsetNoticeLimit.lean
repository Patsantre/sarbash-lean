import Dogma.AssignmentPostingTests


set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Offset.Triangle
open Cut

theorem laterEnough (v e a) (u d : Moment) (le : u.through d=true)
    (h : atNotice v e a u=true) : atNotice v e a d=true := by
  have eq (x : Moment) (g : x.earlier u=true) : x.earlier d=true := by
    simp only [Moment.before_iff,Moment.through_iff] at g le ⊢; omega
  have weak (x : Moment) (g : x.through u=true) : x.through d=true := by
    simp only [Moment.through_iff] at g le ⊢; omega
  obtain ⟨b,k⟩ := (atNotice_iff ..).mp h
  apply (atNotice_iff ..).mpr
  constructor
  · rcases b with (b|b|⟨q,m,n⟩)|j
    · exact .inl (.inl b)
    · exact .inl (.inr (.inl b))
    · exact .inl (.inr (.inr ⟨q,m,eq _ n⟩))
    · exact .inr j
  cases v
  · exact ⟨eq _ k.1,eq _ k.2.1,k.2.2⟩
  · exact eq _ k
  · exact weak _ k
  · exact ⟨eq _ k.1,weak _ k.2⟩
  · exact ⟨weak _ k.1,weak _ k.2⟩

theorem limit_iff (v f t) : priorLimit v f t=true ↔
    ∃ d, Cut.At f.mail f.price.event.move t d ∧ barredAt v f d=true := by
  simp [priorLimit,List.any_eq_true,times_iff]

theorem incomplete (v f t)
    (fit : fitsDate f=true) (inOrder : ordered (proof f)=true)
    (unknown : Cut.boundary f.mail f.price.event.move t=.unknown) :
    timing v f (Cut.boundary f.mail f.price.event.move t) t=.no ↔
      ∃ d, Cut.At f.mail f.price.event.move t d ∧ barredAt v f d=true := by
  rw [←limit_iff,unknown]
  cases h : alreadyReady v f t <;> cases q : priorLimit v f t <;> simp [timing,fit,screen,inOrder,h,q]

theorem noEarlier (v) (f : File) (t d) (r : Cut.At f.mail f.price.event.move t d)
    (h : timing v f (Cut.boundary f.mail f.price.event.move t) t=.yes) :
    barredAt v f d=false := by
  obtain ⟨seen,_,ample⟩ := (timing_iff ..).mp h
  rcases seen with seen|ng
  case inr =>
    obtain ⟨_,_,g,_⟩ := ng
    cases h0 : barredAt v f d
    · rfl
    · have q := (limit_iff ..).mpr ⟨d,r,h0⟩
      rw [q] at g; contradiction
  rcases ((pass ..).mp seen).2.2 with ⟨abs,_⟩|⟨u,g,_,a,b⟩
  · exact False.elim (((Cut.absent ..).mp abs).2.2 ⟨d,r⟩)
  have k := ((Cut.date ..).mp g).2.2.2 d r
  have l := laterEnough v.view v.early (proof f) u d k ((atNotice_iff ..).mpr ⟨a,b⟩)
  have add (x : Moment) (ok : x.earlier u=true) : x.earlier d=true := by
    simp only [Moment.before_iff,Moment.through_iff] at k ok ⊢; omega
  have z : priorRoom v f d=true := by
    by_cases w : v.view=.realBefore
    · rcases ample u g w with first|⟨may,old⟩
      · simp [priorRoom,add _ first]
      · simp [priorRoom,may,add _ old]
    · simp [priorRoom,w]
  simp [barredAt,l,z]

theorem anyExtension (v f t b)
    (blocked : priorLimit v f t=true)
    (keep : ∀ d, Cut.At f.mail f.price.event.move t d → Cut.At b f.price.event.move t d) :
    timing v {f with mail:=b} (Cut.boundary b f.price.event.move t) t≠.yes := by
  obtain ⟨d,x,m⟩ := (limit_iff ..).mp blocked
  intro h
  have k := noEarlier v {f with mail:=b} t d (keep _ x) h
  exact Bool.noConfusion (m.symm.trans k)

theorem deliveredBetween (b m t d) (h : Cut.At b m t d) :
    m.date.through d=true ∧ d.through t=true := by
  obtain ⟨x,_,⟨⟨_,_,_,_,_,_,sent⟩,r,u,v,w⟩,g⟩ := h
  have e := Option.some.inj (u.symm.trans g)
  subst r
  exact ⟨by simp only [Moment.through_iff] at sent v ⊢; omega,w⟩

theorem guaranteedDate (v f t) (b : Mailbox)
    (ready : alreadyReady v f t=true) (fit : fitsDate f=true)
    (full : b.complete=true) (coherent : b.consistent=true)
    (keep : ∀ d, Cut.At f.mail f.price.event.move t d → Cut.At b f.price.event.move t d) :
    timing v {f with mail:=b} (Cut.boundary b f.price.event.move t) t=.yes := by
  simp only [alreadyReady,Bool.and_eq_true,Bool.not_eq_true,beq_iff_eq] at ready
  obtain ⟨⟨someMail,base⟩,room⟩ := ready
  have existsAt : ∃ d, Cut.At b f.price.event.move t d := by
    cases e : times f.mail f.price.event.move t with
    | nil => simp [e,List.isEmpty] at someMail
    | cons d ds =>
      exact ⟨d,keep d ((times_iff ..).mp (by rw [e]; exact .head _))⟩
  have rec : ∃ u, Cut.boundary b f.price.event.move t=.received u := by
    cases e : earliest (times b f.price.event.move t) with
    | none =>
      obtain ⟨d,g⟩ := existsAt
      have k := (times_iff ..).mpr g
      rw [(empty ..).mp e] at k
      cases k
    | some d => exact ⟨d,by simp [Cut.boundary,full,coherent,e]⟩
  obtain ⟨u,r⟩ := rec
  obtain ⟨minDate,before⟩ := deliveredBetween _ _ _ _ (((Cut.date ..).mp r).2.2.1)
  obtain ⟨ordered',current',p⟩ := (pass ..).mp base
  rcases p with ⟨h,_⟩|⟨_,e,_,a,k⟩
  · contradiction
  cases e
  have j := laterEnough _ _ _ _ _ minDate ((atNotice_iff ..).mpr ⟨a,k⟩)
  rw [r,timing_iff]
  refine ⟨.inl ((pass ..).mpr ⟨ordered',current',.inr ⟨u,rfl,before,(atNotice_iff ..).mp j⟩⟩),fit,?_⟩
  intro d q real
  cases q
  have advance (x : Moment) (p : x.earlier f.price.event.move.date=true) : x.earlier u=true := by
    simp only [Moment.before_iff,Moment.through_iff] at p minDate ⊢;omega
  simp [priorRoom,real] at room
  rcases room with h|⟨m,h⟩
  · exact Or.inl (advance _ h)
  exact Or.inr ⟨m,advance _ h⟩

namespace ByAssignment.Current
theorem neverPost (v : Policy) (c f t cut b r xs ok)
    (blocked : priorLimit v.law f t=true)
    (keep : ∀ d, Cut.At f.mail f.price.event.move t d → Cut.At b f.price.event.move t d) :
    exposure v c {f with mail:=b} t cut r xs ok ≠ .ok .yes := by
  intro h
  obtain ⟨⟨n,s,z,k⟩,_⟩ := (riskAt ..).mp h
  have y := ((Verified.posted_iff ..).mp k).2.2.2.2
  exact anyExtension _ _ _ _ blocked keep (((book_iff ..).mp y).2.2.1.2.2.1)

namespace Sample
open Forms Trials
def reported (xs) (known := false) := {prepay with mail:=mail xs known}
def early := letter 20 (day 8)
def later := letter 20 (day 10)
theorem precedes :
    held {} (reported [early]) .general []=.ok .no ∧
    held {} (reported [later]) .general []=.ok .unknown ∧
    held {} (reported [later] true) .general []=.ok .yes ∧
    held {} (reported [later,early] true) .general []=.ok .no ∧
    held {} (reported [letter 40 (day 8)]) .general []=.ok .unknown ∧
    held {} (reported [letter 20 (day 9)]) .general []=.ok .no ∧
    held {} (reported [letter 20 ⟨9,1⟩]) .general []=.ok .unknown ∧
    held {} (reported [letter 20 ⟨9,1⟩] true) .general []=.ok .yes ∧
    held {} {prepay with mail:={mail [early] false with consistent:=false}} .general []=.ok .conflict := by
  repeat' first | apply And.intro | rfl
def lag (known : Bool) :=
  {Forms.file 5 9 0 60 10 with mayPay:=true,mail:=mail [early] known}

theorem datesMatter :
    held {} (lag false) .general []=.ok .no ∧
    held {law:={view:=.list321}} (lag false) .general []=.ok .yes ∧
    held {law:={view:=.words322}} (lag true) .general []=.ok .yes ∧
    held {law:={view:=.codeInclusive}} (lag true) .general []=.ok .no ∧
    held {law:={view:=.words322}} (reported [early]) .general []=.ok .no := by
  repeat' first | apply And.intro | rfl

def mature (xs : List Cession.Mail.Letter) :=
  {Forms.file 5 5 5 60 10 with mayPay:=true,mail:=mail xs false}

theorem readyWithOne :
    held {} (mature [later]) .general []=.ok .yes ∧
    held {} (mature []) .general []=.ok .unknown ∧
    held {} (mature [letter 40 (day 10)]) .general []=.ok .unknown ∧
    held {} {mature [later] with mayPay:=false} .general []=.ok .no ∧
    held {} {mature [later] with mail:=mail [early,later]} .general []=.ok .yes ∧
    held {} (mature [later]) .accepted [9]=.ok .no := by
  repeat' first | apply And.intro | rfl

theorem addedMail (xs : List Cession.Mail.Letter) :
    held {} (reported (early::xs) true) .general [] ≠ .ok .yes := by
  apply neverPost {} {} (reported [early]) (day 20) (day 20) (mail (early::xs)) .general [] true
  · rfl
  rintro d ⟨x,m,q,h⟩
  change x ∈ [early] at m
  simp at m
  subst x
  exact ⟨early,List.mem_cons_self ..,q,h⟩

end Sample
end ByAssignment.Current
end Dogma.Offset.Triangle
