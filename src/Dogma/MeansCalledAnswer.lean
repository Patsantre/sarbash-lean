import Dogma.MeansCalledRows
set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.Called
open Offset

def ask (w : Calendar) (v : View) (a : Docket) (t : Moment) (n : Nat) : Option Evidence := do
  let rows ← consult w v a t
  if n=0 ∨ (rows.any (fun y => y.2==.journalGap))=true then none else
    some (Evidence.conclude (allAmounts rows) (answerAt n))

theorem ask_iff (w : Calendar) (v : View) (a : Docket) (t : Moment) (n : Nat) (e : Evidence) :
    ask w v a t n=some e ↔ ∃ rows, consult w v a t=some rows ∧ 0<n ∧ NoGap rows ∧
      Evidence.conclude (allAmounts rows) (answerAt n)=e := by
  have g (rows : List (Choice × Opinion)) :
      (rows.any (fun y => y.2==.journalGap))=true ↔ ∃ c, (c,.journalGap) ∈ rows := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨⟨c,o⟩,m,h⟩
      have k : o=Opinion.journalGap := (beq_iff_eq ..).mp h
      exact ⟨c,k ▸ m⟩
    · rintro ⟨c,h⟩;exact ⟨_,h,by simp⟩
  simp only [ask,bind,Option.bind_eq_some]
  apply exists_congr; intro rows
  apply and_congr_right;intro _
  split
  · rename_i h
    constructor
    · intro k;cases k
    · rintro ⟨p,u,_⟩
      rcases h with z|k
      · omega
      · obtain ⟨c,x⟩ := (g rows).mp k;exact False.elim (u c x)
  · rename_i h
    have u : NoGap rows := fun c k => h (Or.inr ((g rows).mpr ⟨c,k⟩))
    have p : 0<n := Nat.pos_of_ne_zero (fun e => h (Or.inl e))
    simp [u,p]

theorem answers (w : Calendar) (v : View) (a : Docket) (t : Moment) (n : Nat) (e : Evidence)
    (h : ask w v a t n=some e) (b : Bool) : e.allows b=true ↔
    (b=false ∧ ∃ c s, Known a c ∧ c.path.owns=false ∧ Quota.account v.quota v.law a t c.path=some s) ∨
    (∃ c z, Permitted w v a t c z ∧ answerAt n z=b) := by
  obtain ⟨rows,k,p,_,rfl⟩ := (ask_iff ..).mp h
  obtain ⟨m,f,_⟩ := (consult_iff ..).mp k
  rw [Evidence.conclude_iff]
  constructor
  · rintro ⟨x,mx,q⟩
    obtain ⟨⟨c,y⟩,k',m'⟩ := Joint.collect.mp mx
    cases y with
    | journalGap => simp [atoms] at m'
    | absent actual =>
      have u : x=0 := by simpa [atoms] using m'
      obtain ⟨g,j,_,l⟩ := (opinion_iff _ _ _ _ _ k _ _).mp k'
      cases i : Quota.account v.quota v.law a t c.path <;> cases own : c.path.owns <;> simp [opinion,i,own] at l
      refine Or.inl ⟨?_,c,_,g,own,i⟩
      rw [←q,u];simp [answerAt];omega
    | found r =>
      obtain ⟨z,l,o⟩ := (ends_iff r.maySeek n b).mp ⟨x,m',q⟩
      exact Or.inr ⟨c,z,(correspondence _ _ _ _ _ k _ _).mp ⟨r,k',l⟩,o⟩
  · rintro (⟨rfl,c,s,g,o,j⟩|⟨c,z,r,u⟩)
    · have l := (opinion_iff _ _ _ _ _ k c (.absent (observed a.facts s))).mpr
        ⟨g,m,f,by simp [opinion,j,o]⟩
      exact ⟨0,Joint.collect.mpr ⟨_,l,by simp [atoms]⟩,by simp [answerAt];omega⟩
    · obtain ⟨r,k',l⟩ := (correspondence _ _ _ _ _ k _ _).mpr r
      obtain ⟨x,g,o⟩ := (ends_iff r.maySeek n b).mpr ⟨z,l,u⟩
      exact ⟨x,Joint.collect.mpr ⟨_,k',g⟩,o⟩
def examine (w : Calendar) (v : View) (a : Docket) (d : Presentation.Demand) :=
  if Presentation.good a d then ask w v a d.time d.what.amount else none

theorem examine_iff (w v a d e) :
    examine w v a d=some e ↔ Presentation.Linked a d ∧ ∃ rows, consult w v a d.time=some rows ∧
      NoGap rows ∧ Evidence.conclude (allAmounts rows) (answerAt d.what.amount)=e := by
  unfold examine
  cases h : Presentation.good a d with
  | false => simp [←Presentation.good_iff,h]
  | true =>
    have l := (Presentation.good_iff ..).mp h
    have pos := l.2.2.2.2.2.2.1
    simp [h,l,ask_iff,pos]

theorem canSeek (w v a d e) (h : examine w v a d=some e) :
    e.allows true=true ↔ ∃ c n, Permitted w v a d.time c n ∧ d.what.amount ≤ n := by
  have ok : ask w v a d.time d.what.amount=some e := by
    simpa [examine,(Presentation.good_iff ..).mpr ((examine_iff ..).mp h).1] using h
  simp [answers w v a d.time d.what.amount e ok true,answerAt]

theorem limits (w v a d e) (h : examine w v a d=some e) (yes : e.allows true=true) :
    d.what.amount ≤ a.relation.bound ∧ ∃ n, Admission w a d.time n ∧ d.what.amount ≤ n := by
  obtain ⟨c,y,⟨_,_,n,s,x,k,hearing,_,_,course,_,total⟩,le⟩ :=
    (canSeek w v a d e h).mp yes
  have step := (same _ _ _ _ _ _ course).2.2.2.2.1
  have pos : 0 < d.what.amount := ((examine_iff ..).mp h).1.2.2.2.2.2.2.1
  rw [← total] at le
  have inside := Nat.le_trans le (Nat.min_le_right _ _)
  exact ⟨Nat.le_trans le (Nat.min_le_left _ _),n,hearing,
    Nat.le_trans ((size _ _ _ _ pos).mp inside).1 step⟩



theorem date {w v a d e} (h : examine w v a d=some e) (yes : e.allows true=true) :
    Reached w a d.time ∧ a.history.request.time.earlier d.time=true := by
  obtain ⟨_,n,p,g⟩ := limits _ _ _ _ _ h yes
  have t := ((examine_iff ..).mp h).1.2.2.2.2.2.2.1
  exact onTime p (Nat.lt_of_lt_of_le t g)

theorem old (w v a d) (h : fixed a=true) :
    examine w v a d=Presentation.examine v a d := by
  unfold examine Presentation.examine
  simp only [ask,Instant.ask,fixedRows w v a _ h]

theorem unavailable {w v a d e} (h : examine w v a d=some e)
    (s : ¬Reached w a d.time) : e.allows true=false := by
  apply Bool.eq_false_iff.mpr
  intro g
  exact s (date h g).1

theorem noClaim {w v a d e} (h : examine w v a d=some e)
    (all : ∀ rows, consult w v a d.time=some rows →
      ∀ c r, (c,.found r) ∈ rows →
      min r.refusedOrLate r.booked.principalLeft ≤ max r.canOffset r.canDebit) :
    e.allows true=false := by
  apply Bool.eq_false_iff.mpr
  intro g
  obtain ⟨c,z,f,l⟩ := (canSeek _ _ _ _ _ h).mp g
  obtain ⟨k,rows,s,_⟩ := (examine_iff ..).mp h
  obtain ⟨r,p,q⟩ := (correspondence _ _ _ _ _ s c z).mpr f
  have y := zeroOnly _ _ _ _ _ s _ _ p (all rows s c r p) _ q
  have pos := k.2.2.2.2.2.2.1
  omega

end Dogma.Secondary.Means.Instant.Called
