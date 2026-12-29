import Dogma.InboxBasisSafety
set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 20000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)






def coversAll (d : Stamp) (z : Integrated.Report) (xs : List Cell) :=
  match d with
  | .certified => true
  | .conditional _ _ => z.answer.receipts.all fun m =>
      xs.any fun x => decide (m ∈ x.history.actual.payments)

def Complete (d : Stamp) (z : Integrated.Report) (xs : List Cell) : Prop :=
  match d with
  | .certified => True
  | .conditional _ _ => ∀ m ∈ z.answer.receipts, ∃ x ∈ xs, m ∈ x.history.actual.payments

theorem coversAll_iff (d z xs) : coversAll d z xs=true ↔ Complete d z xs := by
  cases d <;> simp [coversAll,Complete,List.all_eq_true,List.any_eq_true]

structure Finding where
  course : List Cell
  common : List Path
  deriving Repr, DecidableEq

def outcome (s q l xs) := Finding.mk xs (ways s q l xs)

def menu (v d z s q l) :=
  (enumerate v s q z l).map fun ts =>
    (ts.filter (coversAll d z)).map (outcome s q l)

def Includes (v d z s q l) (u : Finding) :=
  ∃ fs, menu v d z s q l=.ok fs ∧ u ∈ fs

theorem menu_iff (v d z s q l u) :
    Includes v d z s q l u ↔ PathOK v s q z l u.course ∧ Complete d z u.course ∧
      u.common=ways s q l u.course := by
  obtain ⟨xs,j⟩ := u
  rw [←enumerate_iff]
  cases e : enumerate v s q z l with
  | error => simp [Includes,menu,e,Except.map]
  | ok ts =>
    have eq {α : Type} (p : α → Prop) (v : α) : (∃ a, v=a ∧ p a) ↔ p v := by
      constructor
      · rintro ⟨a,rfl,h⟩; exact h
      · intro h;exact ⟨_,rfl,h⟩
    simp only [Includes,menu,e,Except.map,Except.ok.injEq,eq,List.mem_map,
      List.mem_filter,coversAll_iff,outcome,Finding.mk.injEq]
    constructor
    · rintro ⟨a,⟨h,g⟩,rfl,rfl⟩
      exact ⟨h,g,rfl⟩
    · rintro ⟨h,g,rfl⟩;exact ⟨_,⟨h,g⟩,rfl,rfl⟩

structure Frame where
  stamp : Stamp
  book : Integrated.Report
  instruction : Answer

def frame (v : Reading) (i : Integrated.Request) (s : Packet) (q : Question) := do
  let z ← ledger v i
  let u ← duty z.2 q.discharge
  keep (simultaneous i s && acceptable i q.discharge u s) (Frame.mk z.1 z.2 (answer u s))

def Ready (v i s) (q : Question) (f : Frame) :=
  OneCut i s ∧ Observed v i f.stamp f.book ∧ Required f.book q.discharge f.instruction.duty ∧
  Relevant i q.discharge f.instruction.duty s ∧ f.instruction=answer f.instruction.duty s

theorem frame_iff (v i s q f) : frame v i s q=some f ↔ Ready v i s q f := by
  simp only [frame,bind,Option.bind_eq_some,keep_iff,Bool.and_eq_true,simultaneous_iff,
    relevant_iff,duty_iff]
  constructor
  · rintro ⟨⟨d,z⟩,k,u,h,⟨w,j⟩,rfl⟩
    exact ⟨w,(ledger_iff ..).mp k,h,j,rfl⟩
  · rintro ⟨w,k,h,j,p⟩
    exact ⟨(f.stamp,f.book),(ledger_iff ..).mpr k,f.instruction.duty,h,⟨w,j⟩,
      congrArg (Frame.mk f.stamp f.book) p⟩

abbrev Hearings := List (List Rated × Except Series.Fault (List Finding))

def allMenus (v : Reading) (f : Frame) (s : Packet) (q : Question) : Except Fault Hearings :=
  if full s then
    let ys := options s
    if ys.isEmpty then .error .clash
    else .ok (ys.map fun a => (a,menu v f.stamp f.book s q (digest s.asOf a)))
  else .error .partialRecord

def located (v f s q ys fs) :=
  ∃ t, allMenus v f s q=.ok t ∧ (ys,.ok fs) ∈ t

theorem location (v f s q ys fs) : located v f s q ys fs ↔
    full s=true ∧ Admissible s ys ∧ menu v f.stamp f.book s q (digest s.asOf ys)=.ok fs := by
  rw [←options_iff]
  cases h : full s with
  | false => simp [located,allMenus,h]
  | true =>
    simp only [located,allMenus,h,if_true,true_and]
    split
    · next t =>
      cases e : options s with
      | nil => simp
      | cons => simp [e,List.isEmpty] at t
    · constructor
      · rintro ⟨t,e,m⟩
        cases Except.ok.inj e
        obtain ⟨x,b,j⟩ := List.mem_map.mp m
        obtain ⟨rfl,p⟩ := Prod.mk.inj j
        exact ⟨b,p⟩
      · rintro ⟨b,p⟩
        exact ⟨_,rfl,List.mem_map.mpr ⟨ys,b,Prod.ext rfl p⟩⟩


end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
