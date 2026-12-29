import Dogma.ChannelRights
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 15000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)


private theorem congrRows {α β γ δ : Type} (f g : α → β) (l r : List α)
    (p : α → γ) (d : α → δ)
    (hp : l.map p=r.map p) (hd : l.map d=r.map d)
    (law : ∀ x ∈ l, ∀ y ∈ r, p x=p y → d x=d y → f x=g y) : l.map f=r.map g := by
  induction l generalizing r with
  | nil => cases r <;> simp_all
  | cons x xs ih =>
    cases r with
    | nil => simp at hp
    | cons y ys =>
      simp only [List.map,List.cons.injEq] at hp hd ⊢
      exact ⟨law x (by simp) y (by simp) hp.1 hd.1, ih ys hp.2 hd.2
        (fun u hu v hv => law u (by simp [hu]) v (by simp [hv]))⟩

variable {i s q z u ys b k s' z' u' ys' b' k'}

theorem sameItems (a : Case i s q z u ys b k) (w : Case i s' q z' u' ys' b' k')
    (g : Fixed q s ys s' ys') (outside : k.course.map context=k'.course.map context) :
    (keep (display s q ys b k)).expenses=(keep (display s' q ys' b' k')).expenses :=
  congrRows (ReturnToDebtor.view s q b) (ReturnToDebtor.view s' q b') k.course k'.course
    (fun e => abstractMail e.history) context (ordered a w) outside
    (fun _ hx _ hy => viewFixed a w g hx hy)

theorem common (m : Case i s q z u ys b k) (r : Path) :
    r ∈ (keep (display s q ys b k)).together ↔
      ∀ x ∈ (keep (display s q ys b k)).expenses, ReturnToDebtor.Choice.Open x r := by
  obtain ⟨ts,h,mem⟩ := (Inbox.graph i (minimal s) q (answer u.duty (minimal s))
    (display (minimal s) q ys b k)).mpr ⟨z,ys,b,k,witness m,rfl⟩
  have eq : ReturnToDebtor.view (minimal s) q b=ReturnToDebtor.view s q b := by
    funext a
    simp only [ReturnToDebtor.view,inspectLine,Hearing.rights,sameGate]
  simpa only [keep,display,Hearing.active,eq,sameGate] using Inbox.common_iff h mem r

theorem claims (m : Case i s q z u ys b k) (x : ReturnToDebtor.View)
    (e : x ∈ (keep (display s q ys b k)).expenses) (d c n r : Nat) :
    x.event.decision=.due d c n r ↔ ReturnToDebtor.claim x q.plan.trigger d c n r := by
  obtain ⟨a,h,eq⟩ := List.mem_map.mp e
  subst x
  simpa only [ReturnToDebtor.view,inspectLine,Hearing.rights,sameGate] using
    exactClaim (witness m) h d c n r

theorem noRepeat (m : Case i s q z u ys b k) {a a' : Series.Entry}
    (p : a ∈ k.course) (r : a' ∈ k.course) (diff : Series.origin a ≠ Series.origin a')
    {x y : Model.Recourse} (hx : x ∈ a.history.actual.payments)
    (hy : y ∈ a'.history.actual.payments) :
    x.payment≠y.payment ∧ (q.unit=.together → x.path=y.path) :=
  onceOnly (witness m) p r diff hx hy

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
