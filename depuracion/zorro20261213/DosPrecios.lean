/- Los dos primeros cocientes de precio y una separación hasta 27/16. -/
import VecinoPrecio
namespace DosPrecios
open VecinasPrefijo TerminalesHuella TechoTerminal FuenteTerminal MinimosTecho
open NacimientoTecho PrecioMinimo FlechaLocal SaltoMinimo
variable {n a b m s : Nat}

def Buena (n : Nat) := n%3≠0 ∧ n%9≠8

theorem derecha (t : Terminal (18*n+13)) :
    Pierde (24*n+16) (18*n+13) := by
  have f : Fuente n (PrioridadR.inicial (16*n+11)) := PrioridadR.selector _ (by omega)
  have u := (valor f).2
  have g := antes f
  have r := VecinoPrecio.menor t (by omega) (M:=24*n+16)
    (by unfold VecinoPrecio.Margen; omega) (by omega)
  exact pierdeMayor (.vuelta (TramoTecho.puente (.base (by omega) (by omega)) f (by omega)))
    (by omega) (by omega) r.2

theorem bajaD (t : ¬Terminal (18*n+13)) (q : Menor (24*n+16) (18*n+13) b) :
    4*b≤54*n+40 := by
  have e : ∃ y, Baja (18*n+13) y := Classical.byContradiction fun g =>
    t (fun y h => g ⟨y,h⟩)
  obtain ⟨y,h⟩ := e
  have := q.2 _ (.unir (.vuelta q.1) (.baja (by omega) (by omega) h))
  unfold Baja at h
  omega

theorem izquierda (t : ¬Terminal (18*n+13)) (u : Buena n) :
    Pierde (24*n+16) (16*n+11) := by
  unfold Buena at u
  have g : Terminal (16*n+11) :=
    (clase (by omega)).mpr (Or.inr ⟨by omega,_,marca n,by omega⟩)
  have f : Fuente n (16*n+11) := ⟨mismo _,g⟩
  have v := VecinoPrecio.menor g (by omega) (M:=24*n+16)
    (by unfold VecinoPrecio.Margen; omega) (by omega)
  obtain ⟨b,r,o⟩ := menorDe (M:=24*n+16) (x:=18*n+13) (by omega) (by omega)
  have w := bajaD t (b:=b) ⟨r,o⟩
  have a := (decidir f rfl v (b:=b) ⟨r,o⟩).2 (by omega)
  rwa [show max (16*n+11) b=16*n+11 by omega] at a

theorem bajaR (f : Fuente n s) (p : Menor (24*n+16) s a) (u : ¬Buena n) :
    9*a≤128*n+83 := by
  unfold Buena at u
  have r : Red (24*n+16) a (16*n+11) :=
    .unir (.vuelta p.1) (.vuelta (TramoTecho.ruta (z:=0)
      (.base (by omega) (by omega)) f.1).1)
  by_cases e : n%3=0
  · have h : Baja (16*n+11) ((32*n+21)/3) := Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
    have := p.2 _ (TramoTecho.baja r h)
    omega
  obtain ⟨k,w⟩ : ∃ k, 16*n+11=18*k+13 ∧ 9*k+1=8*n :=
    ⟨(8*n-1)/9,by omega,by omega⟩
  rw [w.1] at r
  have v : Red (24*n+16) a (24*k+17) :=
    .unir r (.vuelta (.baja (by omega) (by omega) (ramaD k)))
  have := p.2 _ (TramoTecho.baja v (ramaR k))
  omega

theorem resto (t : ¬Terminal (18*n+13)) (u : ¬Buena n) (p : Pierde (24*n+16) m) :
    9*m≤128*n+90 := by
  obtain ⟨s,a,b,f,r,q,_,e⟩ := RazonPrecio.ramas p
  have := bajaR f r u
  have := bajaD t q
  omega

end DosPrecios
#print axioms DosPrecios.derecha
#print axioms DosPrecios.bajaD
#print axioms DosPrecios.izquierda
#print axioms DosPrecios.bajaR
#print axioms DosPrecios.resto
