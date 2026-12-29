import Dogma.ReceiptEvidenceChoice




set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Dogma.ReceiptEvidence
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases RefundDoubt RefundDoubt.Other RefundDoubt.Other.Linked
open NoticeLedger (Letter entries facts)
variable {mode : Linked.Mode} {v : Bases.Reading} {i k : Request}
  {f : NoticeLedger.File} {s : Packet} {q : Question} {c : RefundDoubt.Case}
  {x : Cell} {xs : List Letter} {ys : List Bundle.Rated} {t : Trigger}



theorem received_iff (a : NoticeLedger.Valid f) (closedIn : Closed f.incoming)
    (u : NoticeLedger.Compatible f xs) (w : Witness mode v k (f.packet xs) q c)
    (j : x ∈ c.costs) :
    x.facts.delivered = true ↔
      ∃ p ∈ f.incoming.papers, ∃ g, arrival f.cut p.entry.msg = some g ∧
        g.time.earlier (atEvent x.history.e.second) = true := by
  have r := (Bases.letters w.letters w.series j).2.1
  rw [r,show (f.packet xs).asOf = f.cut from rfl,NoticeLedger.observation (f:=f) u.1 w.letters]
  simp only [NoticeLedger.Before,exactRows a u .delivery closedIn,NoticeLedger.Copy.rows,
    List.mem_map]
  constructor
  · rintro ⟨_,⟨p,m,rfl⟩,e⟩; exact ⟨p,m,e⟩
  · rintro ⟨p,m,e⟩; exact ⟨_,⟨p,m,rfl⟩,e⟩

theorem noAct (u : NoticeLedger.Compatible f xs) (a : Admissible (f.packet xs) ys)
    (no : (facts f t).occurred = .no) :
    ∀ y ∈ ys, act f.cut y.original t = none := by
  intro y m
  have hit := List.mem_map_of_mem Bundle.Rated.original m
  rw [Bundle.original a.1] at hit
  obtain ⟨l,inList,e⟩ := List.mem_map.mp (List.mem_filter.mp hit).1
  rw [←e]
  cases t with
  | dispatch =>
    rw [NoticeLedger.noPost u no] at inList
    contradiction
  | delivery =>
    have neg := NoticeLedger.negative u .delivery no
    cases g : l.msg.got with
    | none => simp [act,arrival,g]
    | some b =>
      have one : l ∈ entries .delivery xs := List.mem_filter.mpr ⟨inList,by simp [g]⟩
      rw [neg] at one
      contradiction

theorem absence (u : NoticeLedger.Compatible f xs) (a : Admissible (f.packet xs) ys)
    (no : (facts f t).occurred = .no) :
    (Breach (f.packet xs) ys t ↔ (f.raw.scope t).expired = .yes) ∧
    ∀ d, Bundle.occurred f.cut d t ys = false ∧ Bundle.prompt f.cut d t ys = false := by
  have neg := noAct u a no
  refine ⟨⟨fun h => h.1,fun h => ⟨h,?_⟩⟩,?_⟩
  · rintro ⟨y,j,_,b,e⟩
    exact Option.noConfusion ((neg y j).symm.trans e)
  intro d
  constructor <;> apply Bool.eq_false_iff.mpr
  · intro b
    obtain ⟨y,j,_,e,_⟩ := (Bundle.action ..).mp b
    exact Option.noConfusion ((neg y j).symm.trans e)
  · intro b
    obtain ⟨y,j,_,_,e,_⟩ := (Bundle.proved ..).mp b
    exact Option.noConfusion ((neg y j).symm.trans e)

def Knowledge (test : Repeat.Test) (x : Cell) :=
  match test with
  | .literal => True
  | .unaware => x.facts.otherKnowledge = false
  | .causal => x.facts.otherKnowledge = false ∧ x.facts.avertible = true



theorem entitlement (u : NoticeLedger.Compatible f xs)
    (no : (facts f .delivery).occurred = .no) (e : f.incoming.scope.expired = .yes)
    (tr : q.plan.notice.trigger = .delivery)
    (w : Witness mode v k (f.packet xs) q c) (j : x ∈ c.costs) (p : Path) :
    Entitled v (f.packet xs) q c.mail x p ↔
      (∀ r, x.history.pick q.plan.election = some r → r = p) ∧
      ((p = .refund ∧ x.facts.noRetention = true) ∨
       (p = .repeatRegress ∧ (v = .separate ∨ x.facts.noRetention = true) ∧
        Knowledge q.plan.notice.test x)) := by
  obtain ⟨b,all⟩ := absence u w.letters no
  have miss := b.mpr e
  obtain ⟨got,soon⟩ := all (atEvent x.history.e.second)
  obtain ⟨_,g,_,s'⟩ := Bases.letters w.letters w.series j
  have d := g.trans got
  have l := s'.trans soon
  cases ht : q.plan.notice.test <;>
    simp [Entitled,Grounds.Independent,Knowledge,tr,ht,d,l,miss,and_assoc]

theorem choice_iff (u : NoticeLedger.Compatible f xs)
    (no : (facts f .delivery).occurred = .no) (e : f.incoming.scope.expired = .yes)
    (tr : q.plan.notice.trigger = .delivery)
    (w : Witness mode v k (f.packet xs) q c) (j : x ∈ c.costs) :
    (.refund ∈ routes (f.packet xs) q c x ∧ .repeatRegress ∈ routes (f.packet xs) q c x) ↔
      ∀ y ∈ group q c x, y.history.pick q.plan.election = none ∧
        y.facts.noRetention = true ∧ Knowledge q.plan.notice.test y := by
  rw [route_iff w j,route_iff w j]
  have hit := fun y m => (grouped q j).2 y m
  constructor
  · rintro ⟨r,g⟩ y m
    have a := (entitlement u no e tr w (hit y m) _).mp (r y m)
    have b := (entitlement u no e tr w (hit y m) _).mp (g y m)
    rcases a.2 with h|h
    · rcases b.2 with k|k
      · cases k.1
      refine ⟨?_,h.2,k.2.2⟩
      cases pick : y.history.pick q.plan.election with
      | none => rfl
      | some p => exact nomatch (a.1 p pick).symm.trans (b.1 p pick)
    · cases h.1
  · intro both
    constructor <;> intro y m <;> obtain ⟨p,r,k⟩ := both y m <;>
      apply (entitlement u no e tr w (hit y m) _).mpr <;> simp [p,r,k]

theorem deliveryChoice {z} (h : run mode v i f q = some z)
    (no : (facts f .delivery).occurred = .no) (e : f.incoming.scope.expired = .yes)
    (tr : q.plan.notice.trigger = .delivery) :
    ∃ c, Witness mode v (NoticeLog.complete i f.raw q) f.raw q c ∧
      Other.table f.raw q c = z ∧
      ∀ x ∈ c.costs,
        ((position f.raw q c x).refund = true ∧ (position f.raw q c x).regress = true ↔
         ∀ y ∈ group q c x, y.history.pick q.plan.election = none ∧
           y.facts.noRetention = true ∧ Knowledge q.plan.notice.test y) := by
  obtain ⟨c,w,b⟩ := existsCase h
  have u := (NoticeLedger.initial ((run_iff ..).mp h).1 []).2
  refine ⟨c,w,b,fun x j => ?_⟩
  simpa only [position,decide_eq_true_eq] using choice_iff u no e tr w j



theorem fulfilled (a : Admissible s ys) (p : s.outcome t = .performed) :
    ¬ Breach s ys t := by
  obtain ⟨m,j,r,g,h,e⟩ := (Immediate.fulfilled ..).mp p
  have hit : m ∈ ys.map Bundle.Rated.original := by
    rw [Bundle.original a.1]
    exact List.mem_filter.mpr ⟨j,r⟩
  obtain ⟨y,k,rfl⟩ := List.mem_map.mp hit
  have time := Bundle.supplied a.1 y k t
  rw [(Immediate.found ..).mpr ⟨g,h,e⟩] at time
  have ok : Bundle.grade t y = true := by
    cases z : Bundle.grade t y <;> simp [z,Evidence.allows] at time ⊢
  exact fun b => b.2 ⟨y,k,ok,g,h⟩

theorem sentOnTime (w : Witness mode v k s q c) (j : x ∈ c.costs)
    (tr : q.plan.notice.trigger = .dispatch) (p : s.outcome .dispatch = .performed)
    (basis : q.basis ≠ .atExpense) :
    .repeatRegress ∉ routes s q c x ∧
    (.refund ∈ routes s q c x ↔ q.basis ≠ .both ∧
      ∀ y ∈ group q c x, (∀ r, y.history.pick q.plan.election = some r → r = .refund) ∧
        y.facts.noRetention = true) := by
  have neg := fulfilled w.letters p
  rw [route_iff w j,route_iff w j]
  constructor
  · intro allowed
    have one := allowed x (grouped q j).1
    simp [Entitled,tr,neg,basis] at one
  · simp only [Entitled,tr,neg,or_false]
    constructor
    · intro ok
      have each (y) (m : y ∈ group q c x) := ok y m
      simp at each
      exact ⟨(each x (grouped q j).1).2.2,fun y m => ⟨(each y m).1,(each y m).2.1⟩⟩
    · rintro ⟨b,all⟩ y m
      simpa [b] using all y m

end Dogma.ReceiptEvidence
