/- Un final del emparejamiento en una clase corresponde exactamente
   a la presencia de un ciclo de T ajeno a 1 en esa clase. -/
import ClaseFuente
namespace FinFuente
open Salidas TechoTerminal EmparejarFuente CadenaFuente ClaseFuente
open PersistenciaTecho FuenteTerminal NacimientoTecho CicloTecho
open TresUnos (trans)
open SaltoTrece (vuelta)
variable {x y a b n m k : Nat}

def Vuelve (x : Nat) := ∃ i j, i<j ∧ iterar i x=iterar j x
def Acaba (x : Nat) := ∃ y, Extremo y ∧ Copa.Junta x y

theorem testigo (p : Extremo y) : ∃ n, Fuente n y ∧ Cierre n ∧ Copa.Junta y (27*n+20) := by
  have h := p.1.1
  obtain ⟨n,f⟩ := corresponde (by omega) p.1.2 (by omega)
  have c := (cierra f).mp p
  refine ⟨n,f,c,?_⟩
  obtain ⟨s,d,r⟩ := c
  rw [unica f d]
  exact TresUnos.trans (reunion r) ⟨1,0,CierreTecho.paso n⟩

theorem unico (p : Extremo a) (q : Extremo b) (e : Copa.Junta a b) : a=b := by
  obtain ⟨n,f,c,t⟩ := testigo p
  obtain ⟨k,g,d,u⟩ := testigo q
  have := MaximoCiclo.unica c d (trans (vuelta t) (trans e u))
  subst k
  exact unica f g

theorem noUno (p : Acaba x) : ¬Copa.Llega x := by
  obtain ⟨y,f,q⟩ := p
  obtain ⟨n,_,c,h⟩ := testigo f
  obtain ⟨d,u⟩ := CierreTecho.retorno c
  intro a
  obtain ⟨i,b⟩ := (Copa.mismo_fin (trans q h)).mp a
  have := u.2.2 i
  omega

theorem repite (r : Copa.Junta x y) (u : 0<k) (v : iterar k y=y) : Vuelve x := by
  obtain ⟨i,j,e⟩ := r
  refine ⟨i,i+k,by omega,?_⟩
  rw [sumar,e,← sumar,Nat.add_comm j k,sumar,v]

theorem ciclo (g : 0<x) (v : Vuelve x) (t : ¬Copa.Llega x) : Acaba x := by
  obtain ⟨i,j,e,r⟩ := v
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt e)
  rw [sumar] at r
  have a : Ciclo (iterar i x) d := by
    refine ⟨by omega,r.symm,?_⟩
    intro l
    rw [← sumar]
    have := TerminalesHuella.positivo g (i+l)
    have z : iterar (i+l) x≠1 := fun q => t ⟨_,q⟩
    omega
  obtain ⟨n,l,c,u⟩ := MaximoCiclo.existeMarca a
  obtain ⟨s,f,b⟩ := c
  have p := (cierra f).mpr ⟨s,f,b⟩
  have j : Copa.Junta x (27*n+20) := ⟨i+l,0,by rw [sumar]; exact u⟩
  have h : Copa.Junta s (27*n+20) := TresUnos.trans (reunion b) ⟨1,0,CierreTecho.paso n⟩
  exact ⟨s,p,trans j (vuelta h)⟩

theorem criterio (g : 0<x) : Vuelve x ↔ Copa.Llega x ∨ Acaba x := by
  constructor
  · intro h
    by_cases p : Copa.Llega x
    · exact .inl p
    exact .inr (ciclo g h p)
  rintro (⟨i,e⟩|⟨y,f,q⟩)
  · exact repite (y:=1) ⟨i,0,e⟩ (by decide : 0<2) (by decide)
  obtain ⟨n,_,c,h⟩ := testigo f
  obtain ⟨d,u⟩ := CierreTecho.retorno c
  exact repite (trans q h) u.1 u.2.1

theorem sinCircuito (p : Extremo x) : ¬Circular x := by
  rintro ⟨k,y,t,_⟩
  exact p.2 _ t

theorem camino (p : Extremo x) (h : Base x m) : 1<m ∧ Alcanza m x :=
  (estructura p.1 h).mp (sinCircuito p)

end FinFuente
#print axioms FinFuente.unico
#print axioms FinFuente.noUno
#print axioms FinFuente.criterio
#print axioms FinFuente.camino
