/- El cierre de índice n marca su ciclo con el valor 27n+20. -/
import NacimientoTecho
namespace CierreTecho
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal TechoTerminal MinimosTecho
open FronteraTecho CicloTecho PersistenciaTecho NacimientoTecho TramoTecho

variable {x n k M d m s : Nat}

theorem paso (n : Nat) : T (18*n+13)=27*n+20 := by
  unfold T
  split <;> omega

theorem retorno (h : Cierre n) :
    ∃ d, Ciclo (27*n+20) d := by
  obtain ⟨s,f,p⟩ := h
  have c : Cerrada (24*n+16) s := ⟨n,f,by omega⟩
  obtain ⟨i,j,_,a⟩ := (transporte c p).mp (caracter c (limites p).1) 0
  have v : VisitaTerminal.Cola (PrioridadR.inicial (18*n+13)) (27*n+20) :=
    VisitaTerminal.lista a (VisitaTerminal.punto f)
  obtain ⟨_,l,⟨r,u,e,_,rfl⟩,q⟩ :=
    VisitaTerminal.anterior (PrioridadR.selector _ (limites p).2.2.1).1 v
  have w := Triangulo.racha _ _ _ e
  have y : iterar (r+2+l) (18*n+13)=27*n+20 := by
    rw [sumar (r+2),sumar r 2,show iterar r (18*n+13)=3^r*u-1 by omega]
    exact q
  rw [show r+2+l=1+(r+1+l) by omega,sumar 1,show iterar 1 (18*n+13)=_ from paso n] at y
  obtain ⟨m,b,g⟩ := nace f p rfl
  have t := Red.unir g p
  refine ⟨r+1+l,by omega,y,?_⟩
  intro j
  have a : 0<iterar j (27*n+20) := positivo (by omega) _
  by_cases v : iterar j (27*n+20)=1
  · have h : Copa.Llega (18*n+13) := ⟨1+j,by rw [sumar 1,show iterar 1 (18*n+13)=_ from paso n]; exact v⟩
    obtain ⟨i,w⟩ := (mismoFin t).mpr h
    have := permanente b.1 i
    have := b.1.1.1
    omega
  omega

theorem indiceDe (u : Exceso M m) :
    ∃ n, 24*n+17≤M ∧ Cierre n ∧ Red M m (18*n+13) := by
  induction M generalizing m with
  | zero => have := u.1.1; have := u.1.2.1; omega
  | succ M ih =>
    by_cases h : ∃ a, Exceso M a ∧ Red (M+1) m a
    · obtain ⟨a,v,r⟩ := h
      obtain ⟨n,b,c,w⟩ := ih v
      exact ⟨n,by omega,c,.unir r (ampliar (Nat.le_succ _) w)⟩
    have p : Nace M m := ⟨u,fun a v r => h ⟨a,v,r⟩⟩
    obtain ⟨n,s,e,f,b,w⟩ := determina p
    exact ⟨n,by omega,⟨s,f,by rwa [← e]⟩,ampliar (Nat.le_succ _) (.unir b w)⟩

theorem equivalencia : (∃ n, Cierre n) ↔ ∃ x d, Ciclo x d := by
  constructor
  · rintro ⟨n,p⟩
    obtain ⟨d,h⟩ := retorno p
    exact ⟨_,d,h⟩
  intro h
  obtain ⟨_,_,p⟩ := CicloTecho.equivalencia.mpr h
  obtain ⟨n,_,u,_⟩ := indiceDe p
  exact ⟨n,u⟩

end CierreTecho
#print axioms CierreTecho.retorno
#print axioms CierreTecho.indiceDe
#print axioms CierreTecho.equivalencia
