import Dogma.ForeignTender



set_option autoImplicit false
namespace Dogma.Foreign
open Actor

def localHelp (benefit : Evidence := .unknown) : Assistance :=
  ⟨30,10,true,true,true,benefit⟩
def riskOn (d : Nat) : Threat :=
  let r := forDebtor (.money 1) 30 d 100
  ⟨30,10,7,9,9,true,true,r.principal,r.proposal⟩
def imminentLoss : Threat := riskOn 7
def sale (day : Nat) : Tender :=
  {frame:=forDebtor (.money 1) 30 day 100,due:=⟨8,9⟩}

def garden (late risk : Bool) (benefit : Evidence := .unknown) : Tender :=
  {sale 9 with due:=if late then ⟨8,9⟩ else ⟨9,9⟩,
               threats:=if risk then [riskOn 9] else [], assistance:=[localHelp benefit]}

theorem two_readings (late risk : Bool) :
    must .listed (garden late risk) = (late || risk) ∧
    must .examples (garden late risk) = true ∧ taken (garden late risk) true = true ∧
    (garden late risk).frame.assigned = false := by
  cases late <;> cases risk <;> decide

theorem independence (v : Reading) (late risk : Bool) (benefit : Evidence) :
    must v (garden late risk benefit) = must v (garden late risk) := by
  cases v <;> cases late <;> cases risk <;> rfl

structure Variant where
  arrears : Bool
  loss : Bool
  mustTake : Bool
  fact : Bool
  deriving Repr, DecidableEq

def readings (v : Reading) (late risk : Evidence) (got : Bool) :=
  late.options.bind fun d => risk.options.map fun a =>
    Variant.mk d a (must v (garden d a)) (taken (garden d a) got)

theorem readings_iff (v : Reading) (late risk : Evidence) (got : Bool) (ans : Variant) :
    ans ∈ readings v late risk got ↔
    ∃ d a, late.allows d = true ∧ risk.allows a = true ∧
      (ans.arrears = d ∧ ans.loss = a) ∧
      (ans.mustTake = true ↔ v = .examples ∨ d = true ∨ a = true) ∧ ans.fact = got := by
  have can (d a : Bool) :
      must v (garden d a) = true ↔ v = .examples ∨ d = true ∨ a = true := by
    cases v <;> simp [(two_readings d a).1,(two_readings d a).2.1]
  have receive (d a : Bool) : taken (garden d a) got = got := by
    cases d <;> cases a <;> cases got <;> rfl
  simp only [readings,Joint.collect,List.mem_map,Evidence.option_iff]
  constructor
  · rintro ⟨d,hd,a,ha,rfl⟩
    exact ⟨d,a,hd,ha,⟨rfl,rfl⟩,can d a,receive d a⟩
  · rintro ⟨d,a,hd,ha,⟨hd',ha'⟩,h,g⟩
    refine ⟨d,hd,a,ha,?_⟩
    have eq := Bool.eq_iff_iff.mpr ((can d a).trans h.symm)
    cases ans
    simp_all

def duty (v : Reading) (late risk : Evidence) :=
  Evidence.conclude (readings v late risk true) Variant.mustTake

theorem gardener :
    duty .listed .unknown .unknown = .unknown ∧
    duty .examples .unknown .unknown = .yes ∧
    duty .listed .no .no = .no ∧ duty .examples .no .no = .yes ∧
    duty .listed .yes .unknown = .yes ∧ duty .listed .unknown .yes = .yes ∧
    duty .examples .conflict .no = .conflict ∧
    grounds .listed (garden true true) = [.overdue,.loss] ∧
    grounds .examples (garden true true) = [.overdue,.loss,.management] ∧
    must .examples {garden false false with selectPerson:=[.law]} = false ∧
    must .examples {garden false false with assistance:=[{localHelp with forWhom:=11}]} = false ∧
    must .examples {garden false false with assistance:=[{localHelp with ownRisk:=false}]} = false := by decide

theorem neighbouringConflict :
    ¬ ∃ b : Bool, b = must .listed (garden false false) ∧
      b = must .examples (garden false false) := by
  rintro ⟨b,h,g⟩
  exact (by decide : must .listed (garden false false) ≠ must .examples (garden false false))
    (h.symm.trans g)

def sublease : Tender := sale 9
def dueToTenant (amount : Nat) : Bond :=
  ⟨9,18,4,.agreement,30,10,.doAct,.money 1,amount⟩

theorem tenant :
    sublease.frame.principal.debtor = 10 ∧ (dueToTenant 80).debtor = 30 ∧
    must .listed sublease = true ∧ sublease.threats = [] ∧
    must .listed (sale 8) = false ∧
    must .listed {sublease with excuseDelay:=true} = false ∧
    must .listed {sublease with selectPerson:=[.regulation]} = false ∧
    must .listed {sublease with frame:=forDebtor (.thing 2) 30 9 100} = false := by decide

theorem exclusions :
    must .listed {sale 7 with threats:=[imminentLoss]} = true ∧
    must .listed {sale 7 with threats:=[{imminentLoss with holder:=11}]} = false ∧
    must .listed {sale 7 with threats:=[{imminentLoss with owner:=11}]} = false ∧
    must .listed {sale 7 with threats:=[{imminentLoss with enforcementAsset:=10}]} = false ∧
    must .listed {sale 7 with threats:=[{imminentLoss with fromEnforcement:=false}]} = false ∧
    must .listed {sale 7 with frame:=bank true} = true ∧
    must .listed {sale 7 with frame:=bank false} = false ∧
    must .listed {sale 7 with frame:=bank true,elsewhereDefective:=true} = false := by decide

def instalment (r : Nat) : Frame :=
  {forDebtor (.money 1) 30 7 40 with directions:=[{instruction true false with
    what:={(instruction true false).what with performer:=r}}]}

theorem combine_parts :
    must .listed {sale 7 with frame:=instalment 30} = false ∧
    must .listed {sale 7 with frame:=instalment 30,partRules:=[⟨.terms,7,some 7,some 40⟩]} = true ∧
    must .listed {sale 7 with frame:=instalment 30,partRules:=[⟨.terms,7,some 7,some 41⟩]} = false ∧
    must .listed {sale 7 with frame:=instalment 31,partRules:=[⟨.terms,7,some 7,some 40⟩]} = false ∧
    must .listed {sale 7 with frame:=instalment 30,partRules:=[⟨.terms,7,some 7,some 40⟩],selectPerson:=[.contract]} = false := by decide
end Dogma.Foreign
