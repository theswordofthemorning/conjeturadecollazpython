/- Tercera pendiente, con cota separada para todas las demás. -/
import PuentePrecio
namespace TercerPrecio
open VecinasPrefijo TerminalesHuella TechoTerminal FuenteTerminal MinimosTecho
open NacimientoTecho PrecioMinimo FlechaLocal SaltoMinimo DosPrecios
variable {n k s m a : Nat}

def Puente (n : Nat) := ∃ k, 9*k+1=8*n ∧ Buena k

theorem tercera (t : ¬Terminal (18*n+13)) (e : 9*k+1=8*n) (u : Buena k) :
    Pierde (24*n+16) (16*k+11) ∧ 16*(24*n+17)=27*(16*k+11)+23 := by
  have f : Fuente n (16*n+11) :=
    ⟨mismo _,PuentePrecio.terminalP (by omega)⟩
  obtain ⟨b,r,o⟩ := menorDe (M:=24*n+16) (x:=18*n+13) (by omega) (by omega)
  have w := bajaD t (b:=b) ⟨r,o⟩
  have z := (decidir f rfl (PuentePrecio.menor e u) (b:=b) ⟨r,o⟩).2 (by omega)
  rw [show max (16*k+11) b=16*k+11 by omega] at z
  exact ⟨z,by omega⟩

theorem segundaR (f : Fuente n s) (p : Menor (24*n+16) s a)
    (u : ¬Buena n) (g : ¬Puente n) : 81*a≤1024*n+619 := by
  have r : Red (24*n+16) a (16*n+11) :=
    .unir (.vuelta p.1) (.vuelta (TramoTecho.ruta (z:=0)
      (.base (by omega) (by omega)) f.1).1)
  unfold Buena at u
  by_cases e : n%3=0
  · have h : Baja (16*n+11) ((32*n+21)/3) := Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
    have := p.2 _ (TramoTecho.baja r h)
    omega
  let k := (8*n-1)/9
  have w : 9*k+1=8*n := by unfold k; omega
  have z : ¬Buena k := fun j => g ⟨k,w,j⟩
  have h : Fuente k (PrioridadR.inicial (16*k+11)) := PrioridadR.selector _ (by omega)
  have := antes h
  have := (valor h).2
  obtain ⟨b,v,o⟩ := menorDe (M:=24*k+16) (x:=PrioridadR.inicial (16*k+11)) (by omega) (by omega)
  have t := bajaR h (a:=b) ⟨v,o⟩ z
  have j := TramoTecho.ruta (M:=24*k+16) (z:=0) (.base (by omega) (by omega)) h.1
  have l : Red (24*n+16) (16*k+11) b :=
    PersistenciaTecho.ampliar (by omega) (.unir j.1 v)
  have := p.2 b (.unir r (.unir (PuentePrecio.llega w) l))
  omega

theorem resto (t : ¬Terminal (18*n+13)) (u : ¬Buena n) (g : ¬Puente n)
    (p : Pierde (24*n+16) m) : 4*m≤54*n+40 := by
  obtain ⟨s,a,b,f,r,q,_,e⟩ := RazonPrecio.ramas p
  have := segundaR f r u g
  have := bajaD t q
  omega

end TercerPrecio
#print axioms TercerPrecio.tercera
#print axioms TercerPrecio.segundaR
#print axioms TercerPrecio.resto
