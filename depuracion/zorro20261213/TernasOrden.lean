/- Comparar el número de pares con las ocupaciones de tres posiciones.
   Se certifican los dos extremos por bloque y su amplificación a m. -/
import OrdenCalendario
namespace Franjas.Orden
set_option maxHeartbeats 10000000
set_option maxRecDepth 5000
abbrev Par := Nat × Nat
abbrev Terna := Nat × Nat × Nat
def caras := (List.range 6).map (·+1)
def pares : List Par :=
  caras.flatMap fun a => (caras.filter (a < ·)).map fun b => (a,b)
def ternas : List Terna :=
  pares.flatMap fun (a,b) => (caras.filter (b < ·)).map fun c => (a,b,c)
def toma (e : Terna) (j : Nat) := [e.1,e.2.1,e.2.2].contains j
def P (x : Par) : Nat :=
  (if x.1=1 then 1 else 0)+(if x.1+1=x.2 then 1 else 0)+(if x.2=6 then 1 else 0)
def Q (e : Terna) (x : Par) : Nat :=
  (if toma e x.1 then 1 else 0)+(if toma e x.2 then 1 else 0)
def infimo (e : Terna) :=
  if pares.any (fun x => P x == 0 && Q e x == 0) then 0 else 1
def supremo (e : Terna) :=
  if pares.any (fun x => P x == 2 && Q e x == 2) then 4 else 3
def testigo (e : Terna) (t : Nat) := pares.any fun x => pares.any fun y =>
  P x == t/2 && Q e x == t-t/2 && P y == t-t/2 && Q e y == t/2 &&
  ((x.1 ≤ y.1 && x.2 ≤ y.2) || (y.1 ≤ x.1 && y.2 ≤ x.2))
def revision (e : Terna) :=
  pares.all (fun x => infimo e ≤ P x + Q e x && P x + Q e x ≤ supremo e) &&
  testigo e (infimo e) && testigo e (supremo e)

theorem casos : pares.length=15 ∧ ternas.length=20 ∧ ternas.all revision=true ∧
    (ternas.filter fun e => infimo e == 1).length=10 ∧
    (ternas.filter fun e => supremo e == 3).length=10 ∧
    (ternas.filter fun e => infimo e == 1 && supremo e == 3).length=6 := by
  decide +kernel

theorem cotas (e : Terna) (b : e ∈ ternas) (l : List Par)
    (h : ∀ x ∈ l, x ∈ pares) :
    l.length*infimo e ≤ (l.map P).sum+(l.map (Q e)).sum ∧
    (l.map P).sum+(l.map (Q e)).sum ≤ l.length*supremo e := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have z := List.all_eq_true.mp casos.2.2.1 e b
    simp only [revision,Bool.and_eq_true] at z
    have t := List.all_eq_true.mp z.1.1 x (h x (by simp))
    simp only [Bool.and_eq_true,decide_eq_true_eq] at t
    have v := ih (fun y k => h y (by simp [k]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem umbrales {m a b t : Nat} (l : m*a≤t) (u : t≤m*b)
    (p q : Nat) (c : p+q=t) : (m*a+1)/2≤max p q ∧ min p q≤m*b/2 := by omega

theorem alcanza (t m : Nat) (h : t=0 ∨ t=1 ∨ t=3 ∨ t=4) :
    let p := (m-m/2)*(t/2)+(m/2)*(t-t/2)
    let q := (m-m/2)*(t-t/2)+(m/2)*(t/2)
    min p q=m*t/2 ∧ max p q=(m*t+1)/2 := by
  rcases h with rfl|rfl|rfl|rfl <;> dsimp <;> omega

#print axioms casos
#print axioms cotas
#print axioms umbrales
#print axioms alcanza
end Franjas.Orden
