import Dogma.WireSchedules
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Plural.HolderCoincidence.Exact
open Active External External.Schedule BurdenSeveral BurdenSeveral.Portions
open External.Schedule.Expense (Request names duty size)
open Dogma.Cession.Policy.Insurance.Batch (Ordered chronological chronological_iff)


def header (b : Record) :=
  let r := b.r
  let x := r.x
  let ws := rows r
  b.timing==.exactMarks && b.dependenciesKnown==.yes && b.edges.all (link ws) &&
    Payout.inScopeOf r && x.complete==.yes && decide (0<x.c.scale) &&
    (letters x).all (coherent x) && Many.distinct (External.ids x) &&
    chronological (stamps ws) &&
    ws.all (fun w => authentic x.c w && allows x w==some true)

structure Dated (b : Record) : Prop where
  time : b.timing = .exactMarks
  known : b.dependenciesKnown = .yes
  links : ∀ e∈b.edges, Prior (rows b.r) e
  solidary : fromAll b.r.x.c=true
  payer : b.r.payer∈names b.r
  holder : b.r.holder∈holders b.r
  amounts : ∀ k∈Payout.rights b.r, ticks b.r.x.c b.r.payer k=some (Portions.due b.r k)
  total : sumOf (Portions.due b.r) (Payout.rights b.r)=size b.r
  complete : b.r.x.complete=.yes
  scale : 0<b.r.x.c.scale
  mail : ∀ p∈letters b.r.x, coherent b.r.x p=true
  ids : Many.Distinct (External.ids b.r.x)
  ordered : Ordered (stamps (rows b.r))
  receipts : ∀ w∈rows b.r, Received b.r w ∧ Counts b.r.x w

theorem header_iff (b) : header b = true ↔ Dated b := by
  have a : about b.r.x.c b.r.payer b.r.holder=true ↔
      b.r.payer∈names b.r ∧ b.r.holder∈holders b.r := endpoints ..
  simp only [header,Payout.inScopeOf,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,link_iff,Many.distinct_iff,chronological_iff,permitted,received_iff b.r,a,and_assoc]
  exact ⟨fun ⟨t,u,l,s,p,k,m,n,c,a,h,i,o,r⟩ => ⟨t,u,l,s,p,k,m,n,c,a,h,i,o,r⟩,
    fun g => ⟨g.time,g.known,g.links,g.solidary,g.payer,g.holder,g.amounts,g.total,
      g.complete,g.scale,g.mail,g.ids,g.ordered,g.receipts⟩⟩

theorem Dated.fresh {b} (d : Dated b) : Fresh (rows b.r) := by
  have h := d.ids
  unfold External.ids at h
  generalize (letters b.r.x).map (fun p => p.notice.uid)=xs at h
  induction xs with
  | nil => exact h
  | cons _ _ ih => cases h with | cons _ t => exact ih t

theorem calendar {b} (h : Dated b) {ys} (m : ys ∈ sequences (rows b.r)) :
    Ordered (stamps ys) ∧ (∀ e∈b.edges, Prior ys e) ∧
    ∀ a w t, ys=a++w::t → ∀ u∈t, w.uid≠u.uid := by
  have p := (sequences_iff h.fresh).mp m
  exact ⟨p.same ▸ h.ordered,fun e i => (causal p e).mp (h.links e i),
    fun _ _ _ a => noReplay p h.fresh a⟩

def credited (r : Request) (ys : List Wire) (k : Person) (i : Key) :=
  taken r ys (fun w => w.uid == i) k

def agreesWith (r : Request) (ys : List Wire) :=
  book r ys == book r (rows r) && (Payout.rights r).all fun k =>
    (rows r).all fun w => credited r ys k w.uid == credited r (rows r) k w.uid

def Stable (r : Request) :=
  ∀ ys, Within (rows r) ys → book r ys = book r (rows r) ∧
    ∀ k∈Payout.rights r, ∀ w∈rows r, credited r ys k w.uid = credited r (rows r) k w.uid

theorem priorStable {b} (g : Fit b) : Dated b ∧ Stable b.r := by
  refine ⟨⟨g.time,g.known,g.links,g.solidary,g.payer,g.holder,g.amounts,g.total,
    g.complete,g.scale,g.mail,g.ids,g.ordered,g.receipts⟩,?_⟩
  intro ys p
  exact ⟨(invariant g p).symm,fun k m w _ =>
    (everyPart g p k m (fun u => u.uid == w.uid)).1.symm⟩



def consistent (b : Record) :=
  check b || (header b && (sequences (rows b.r)).all (agreesWith b.r))

theorem consistent_iff (b) : consistent b=true ↔ Dated b ∧ Stable b.r := by
  simp only [consistent,Bool.or_eq_true,Bool.and_eq_true,check_iff,header_iff]
  refine ⟨?_,fun ⟨h,p⟩ => Or.inr ⟨h,?_⟩⟩
  · rintro (g|⟨h,m⟩)
    · exact priorStable g
    refine ⟨h,?_⟩
    simpa [Stable,List.all_eq_true,sequences_iff h.fresh,agreesWith] using m
  · simpa [Stable,List.all_eq_true,sequences_iff h.fresh,agreesWith] using p

def read (b : Record) := if consistent b then some (answer b.r (rows b.r)) else none

theorem read_iff (b a) : read b = some a ↔ Dated b ∧
    (∃ ys, Within (rows b.r) ys) ∧
    ∀ ys, Within (rows b.r) ys → answer b.r ys = a ∧
      ∀ k∈Payout.rights b.r, ∀ w∈rows b.r, credited b.r ys k w.uid =
        credited b.r (rows b.r) k w.uid := by
  rw [read,ite_some_none_eq_some,consistent_iff]
  constructor
  · rintro ⟨⟨d,s⟩,rfl⟩
    exact ⟨d,⟨_,original _⟩,fun ys p => ⟨by simp only [answer,(s ys p).1],(s ys p).2⟩⟩
  rintro ⟨d,_,h⟩
  have e := (h _ (original _)).1
  refine ⟨⟨d,fun ys p => ⟨?_,(h ys p).2⟩⟩,e⟩
  exact congrArg Payout.Answer.external ((h ys p).1.trans e.symm)

theorem preserves {b a} (h : inspect b = some a) : read b = some a := by
  obtain ⟨c,rfl⟩ := (ite_some_none_eq_some ..).mp h
  simp [read,consistent,c]

theorem divergence {b ys zs k w} (i : k∈Payout.rights b.r) (m : w∈rows b.r)
    (p : Within (rows b.r) ys) (q : Within (rows b.r) zs)
    (h : credited b.r ys k w.uid ≠ credited b.r zs k w.uid) : read b = none := by
  cases g : read b with
  | none => rfl
  | some a =>
    have u := ((read_iff ..).mp g).2.2
    exact (h (((u ys p).2 k i w m).trans ((u zs q).2 k i w m).symm)).elim

end Dogma.Plural.HolderCoincidence.Exact
