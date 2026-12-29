import Dogma.AgencyPosted
import Dogma.NatureRemainderTests


set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Redress.Nature.Remainder.Routed
open Agency Agency.Ledger Agency.Posted

structure Request where
  basis : Bond
  demand : Demand
  deriving Repr,DecidableEq

def matchesBook (x : Trial) (r : Request) (f : Recipient.File) (xs : List Leg) :=
  x.contract==r.basis && f.bond==r.basis && valid f xs && (rows xs).all (x.born.through ·.time)

def Consistent (x : Trial) (r : Request) (f : Recipient.File) (xs : List Leg) :=
  x.contract=r.basis ∧ f.bond=r.basis ∧ Proven f xs ∧ ∀ y∈rows xs,x.born.through y.time=true

theorem coherent (x r f xs) : matchesBook x r f xs=true ↔ Consistent x r f xs := by
  simp [matchesBook,Consistent,valid_iff,List.all_eq_true,and_assoc]

theorem filter (x t ys) (h : ∀ e∈ys,x.born.through (e : Item Delivery).time=true) :
    volume x.contract t (past x t ys)=volume x.contract t ys := by
  unfold past
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have b := h y (by simp)
    have d := ih (fun z u => h z (List.mem_cons_of_mem _ u))
    simp only [Moment.inside] at d
    cases e : y.time.through t <;> simp [Moment.inside,b,e,volume,d]

theorem coincide (v x t r f xs) (h : Consistent x r f xs) :
    volume x.contract t (past x t (entries v f xs))=total v f xs t := by
  rw [filter _ _ _ (date v f xs _ h.2.2.1 h.2.2.2)]
  rw [h.1.trans h.2.1.symm]
  exact (paid v f xs t h.2.2.1).1

def hear (v p x t r f xs) :=
  if matchesBook x r f xs then consider p x t (entries v f xs) r.demand else none

theorem decision (v p x t r f xs) : hear v p x t r f xs=some true ↔
    Consistent x r f xs ∧ Text p x t (entries v f xs) r.demand := by
  cases e : matchesBook x r f xs <;> simp [hear,←coherent,e,recover]

theorem negative (v p x t r f xs) : hear v p x t r f xs=some false ↔
    Consistent x r f xs ∧ Intact x t (entries v f xs) ∧ ¬Text p x t (entries v f xs) r.demand := by
  cases e : matchesBook x r f xs <;> simp [hear,←coherent,e,rejection]

theorem amount (v p x t r f xs) (h : hear v p x t r f xs=some true) :
    0<r.demand.quantity ∧ total v f xs t+r.demand.quantity≤x.contract.units ∧
    (x.parts=false → total v f xs t+r.demand.quantity=x.contract.units) ∧
    Counted v f t (report f xs) (total v f xs t) := by
  obtain ⟨k,_,⟨n,b,a,u,z⟩,_⟩ := (decision ..).mp h
  rw [←received_iff,coincide _ _ _ _ _ _ k] at b
  subst n
  exact ⟨a,u,fun g => z.resolve_left (by simp [g]),((paid v f xs t k.2.2.1).2.1 _).mp rfl⟩

theorem gone (v p x t r f xs) (h : Consistent x r f xs)
    (k : Intact x t (entries v f xs)) (d : x.contract.units≤total v f xs t) :
    hear v p x t r f xs=some false := by
  exact (negative ..).mpr ⟨h,k,fun e => by
    obtain ⟨a,b,_⟩ := amount _ _ _ _ _ _ _ ((decision ..).mpr ⟨h,e⟩)
    omega⟩
end Dogma.Redress.Nature.Remainder.Routed
