import CodexBOptimoCadena
import CodexBLotesCadena

/- Codex B · El enunciado por viajero se obtiene de la lista
   original de QuinceMenos, sin tablas exteriores como hipótesis. -/
namespace CodexBPadresCadena
open Salidas Reinicios CodexBDatosCadena CodexBPrefijoCadena CodexBCuotaCadena
open CodexBCadenaAguda CodexBExcesoPar CodexBDosPares CodexBOptimoCadena
open CodexBCotasCadena CodexBAlzaCadena
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x j c d y z u v q : ℕ}

theorem regla (a : x%589824∈QuinceMenos.pendientes) (l : j≤16)
    (e : c=coste (x%589824) j) : Regla x j c := by
  have f := List.all_eq_true.mp CodexBLotesCadena.todos _ a
  constructor
  · rw [fila,Bool.and_eq_true,decide_eq_true_eq] at f
    exact f.1.trans (Nat.mod_le _ _)
  · rw [e]
    exact rango _ _
  · intro v
    rw [e]
    have t := CodexBAlzaCadena.sube (t:=x/589824) (v:=v) l f
    rw [Nat.mod_add_div] at t
    exact t
  · intro y d g
    have h := CodexBCuatroImpares.todas a l g.2.1 g.2.2
    omega
  exact fun y d g=>no_sobra a l e g.2.2 g.2.1

theorem universal (a : x%589824∈QuinceMenos.pendientes) (l : j≤16)
    (e : c=coste (x%589824) j) :
    (∀ y d, Visita x j y d → peso j x+delta c≤peso d y ∧
      pares j x+c≤pares d y ∧ j+c+delta c≤d) ∧
    (∀ y d, (Visita x j y d ∧ peso d y≤peso j x+delta c) ↔
      Principal x j c y ∧ d=j+c+delta c) ∧
    (∀ y z, Principal x j c y → Principal x j c z → y=z) ∧
    (∀ y d, Empata x j c y d ↔
      ∃ z q, Principal x j c z ∧ Rama z y q ∧ d=j+c+delta c+q) := by
  have t := regla a l e
  exact ⟨fun _ _=>minimos t,fun _ _=>rigida t,fun _ _=>unico t,fun _ _=>cadena t⟩

theorem fija (a : x%589824∈QuinceMenos.pendientes) (l : j≤16)
    (e : c=coste (x%589824) j) (h : Principal x j c z) :
    Empata x j c y d ↔ ∃ q, d=j+c+delta c+q ∧ Rama z y q := by
  have t := regla a l e
  rw [cadena t]
  constructor
  · rintro ⟨v,q,p,s,g⟩
    exact ⟨q,g,unico t p h ▸ s⟩
  rintro ⟨q,g,s⟩
  exact ⟨z,q,h,s,g⟩

theorem cuenta (a : x%589824∈QuinceMenos.pendientes) (l : j≤16)
    (e : c=coste (x%589824) j) (h : Principal x j c z) :
    (∃ y, Empata x j c y (j+c+delta c+q)) ↔ 3^q∣z+1 := by
  rw [←posibles]
  constructor
  · rintro ⟨y,t⟩
    obtain ⟨k,b,v⟩ := (fija a l e h).mp t
    exact ⟨y,by rwa [Nat.add_left_cancel b]⟩
  rintro ⟨y,v⟩
  exact ⟨y,(fija a l e h).mpr ⟨q,rfl,v⟩⟩

theorem por_fecha (a : x%589824∈QuinceMenos.pendientes) (l : j≤16)
    (e : c=coste (x%589824) j) (s : Empata x j c y d) (g : Empata x j c z d) :
    y=z := by
  obtain ⟨v,i,t,h,p⟩ := (cadena (regla a l e)).mp s
  obtain ⟨q,w,r⟩ := (fija a l e t).mp g
  rw [show q=i by omega] at r
  exact igual h r

theorem dos_pares (a : x%589824∈QuinceMenos.pendientes) (l : j≤16)
    (s : Aguda x y j d) : coste (x%589824) j=2 ∧ Empata x j 2 y d := by
  obtain ⟨p,u,g,t⟩ := s
  have r := regla a l rfl
  have b := pares_min r (d:=d) (y:=y) ⟨p,u,g⟩
  have h := r.rango
  exact ⟨by omega,⟨p,u,g⟩,t⟩

end CodexBPadresCadena
#print axioms CodexBPadresCadena.regla
#print axioms CodexBPadresCadena.universal
#print axioms CodexBPadresCadena.fija
#print axioms CodexBPadresCadena.cuenta
#print axioms CodexBPadresCadena.por_fecha
#print axioms CodexBPadresCadena.dos_pares
