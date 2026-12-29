import Dogma.OtherSetoffProspect
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Offset.Delegated.Terms.Prospect




def after (t : Moment) : Moment := ⟨t.day,t.pos+1⟩
def first (b : Book) := waitUntil b.claims.passive
  (waitUntil b.claims.active (after b.claims.notice.time))

theorem threshold (b k) : (first b).through k=true ↔
    b.claims.notice.time.earlier k=true ∧ ready b.claims.active k=true ∧
      ready b.claims.passive k=true := by
  rw [first,waitUntil_iff,waitUntil_iff]
  have j : (after b.claims.notice.time).through k=true ↔
      b.claims.notice.time.earlier k=true := by
    simp only [after,Moment.through_iff,Moment.before_iff]; omega
  rw [j,and_assoc]

theorem earliest (b) : b.claims.notice.time.earlier (first b)=true ∧
    ready b.claims.active (first b)=true ∧ ready b.claims.passive (first b)=true :=
  (threshold ..).mp (by simp [Moment.through])

theorem fixedPoint (v b) : effect v b (first b) = first b := by
  by_cases g : v.early=.whenReceived
  · simp [effect,operative,g]
  have d (x) (w : ready x (first b)=true) : waitUntil x (first b)=first b := by
    have m : (waitUntil x (first b)).through (first b)=true :=
      (waitUntil_iff ..).mpr ⟨by simp [Moment.through],w⟩
    have l := ((waitUntil_iff x (first b) (waitUntil x (first b))).mp
      (by simp [Moment.through])).1
    simp only [Moment.through_iff] at m l
    have anti (y z : Moment) (a : y.through z=true) (c : z.through y=true) : y=z := by
      cases y; cases z; simp only [Moment.through_iff,Moment.mk.injEq] at *; omega
    exact anti _ _ ((Moment.through_iff ..).mpr m) ((Moment.through_iff ..).mpr l)
  obtain ⟨_,a,p⟩ := earliest b
  simp only [effect,operative,if_neg g,d _ a,d _ p]

theorem servedBeforeEffect (v b) (k : Moment) : k.through (effect v b k)=true := by
  unfold effect operative
  split
  · simp [Moment.through]
  exact ((waitUntil_iff _ _ _).mp ((waitUntil_iff _ _ _).mp
    (show (waitUntil b.claims.passive (waitUntil b.claims.active k)).through
      (waitUntil b.claims.passive (waitUntil b.claims.active k))=true by simp [Moment.through])).1).1

theorem minimum (v b c s k p) (a : b.claims.notice.time.earlier k=true)
    (h : p ∈ preview v b c s k) : (first b).through (effect v b k)=true := by
  apply (threshold ..).mpr
  have t := servedBeforeEffect v b k
  have u := (available_iff ..).mpr ((preview_iff ..).mp h).2.2
  simp only [available,Bool.and_eq_true] at u
  refine ⟨?_,u.1.1.1.1.1,u.1.1.1.1.2⟩
  simp only [Moment.through_iff,Moment.before_iff] at *
  omega

theorem within (v b k) (t : (first b).through k=true)
    (h : Clear v b.claims k) : Clear v b.claims (first b) := by
  obtain ⟨_,_,a,p,live,second⟩ := h
  have lift (x : Option Moment) (ok : ¬ ∃ e, x=some e ∧ e.earlier k=true) :
      ¬ ∃ e, x=some e ∧ e.earlier (first b)=true := by
    rintro ⟨e,u,w⟩
    apply ok; refine ⟨e,u,?_⟩
    simp only [Moment.through_iff,Moment.before_iff] at *
    omega
  obtain ⟨_,x,y⟩ := earliest b
  simp only [ready,Bool.or_eq_true,due_iff] at x y
  exact ⟨x,y,a,p,lift _ live,second.imp_left (lift _)⟩

def future (v : Reading) (b : Book) (s : Size) := preview v b .sent s (first b)

theorem future_iff (v b s p) :
    p ∈ future v b s ↔ ∃ k, b.claims.notice.time.earlier k=true ∧ p ∈ preview v b .sent s k := by
  constructor
  · exact fun m => ⟨first b,(earliest b).1,m⟩
  rintro ⟨k,w,h⟩
  have l := minimum _ _ _ _ _ _ w h
  obtain ⟨g,_,c⟩ := (preview_iff ..).mp h
  apply (preview_iff ..).mpr
  refine ⟨g,?_,?_⟩
  · simp [Moment.through,(earliest b).1]
  rw [fixedPoint]
  exact within v b _ l c

theorem prospect_iff (v b s p) :
    p ∈ future v b s ↔ b.claims.notice.what.received=none ∧
      ∃ k cut, b.claims.notice.time.earlier k=true ∧
        answer v b k p ∈ report v (delivered b k) .sent s cut := by
  rw [future_iff]
  constructor
  · rintro ⟨k,t,h⟩
    obtain ⟨n,m⟩ := (realized v b .sent s k p (effect v b k)).mp
      ⟨h,by simp [Moment.through]⟩
    exact ⟨n,k,_,t,m⟩
  rintro ⟨n,k,cut,t,m⟩
  exact ⟨k,t,((realized ..).mpr ⟨n,m⟩).1⟩

theorem availableAt (v b s p cut) :
    (∃ k, b.claims.notice.time.earlier k=true ∧ p ∈ preview v b .sent s k ∧
        (effect v b k).through cut=true) ↔
    p ∈ future v b s ∧ (first b).through cut=true := by
  constructor
  · rintro ⟨k,t,h,r⟩
    have w := minimum _ _ _ _ _ _ t h
    refine ⟨(future_iff ..).mpr ⟨k,t,h⟩,?_⟩
    simp only [Moment.through_iff] at *
    omega
  rintro ⟨m,h⟩
  exact ⟨first b,(earliest b).1,m,by rw [fixedPoint]; exact h⟩

theorem amounts (v b c s k p) (h : p ∈ preview v b c s k) :
    p.balance.cash=b.cash ∧ p.balance.net=amount b.claims ∧
    p.balance.left+p.balance.net+p.balance.cash=b.original.units ∧
    p.balance.counter+p.balance.net=b.claims.active.b.units := by
  have m := ((realized v b c s k p (effect v b k)).mp ⟨h,by simp [Moment.through]⟩).2
  exact conserved m

end Dogma.Offset.Delegated.Terms.Prospect
