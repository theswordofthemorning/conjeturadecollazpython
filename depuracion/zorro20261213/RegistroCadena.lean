/- Un precio récord anterior a la primera salida da una flecha
   de la cadena activa. Su destino se distingue por ese precio. -/
import RecordGanancia
namespace RegistroCadena
open Salidas TechoTerminal MinimosTecho EmparejarTecho EmparejarFuente
open RecordFuente SaltoMinimo PrimeraMarca RecordGanancia
variable {M m n k x y h j S i : Nat}

def Extra (M m n x : Nat) :=
  Pierde (24*n+16) x ∧ m<x ∧ Nodo x ∧ Red M m x ∧ ¬Circuito M x

theorem distinto (p : Extra M m n x) (q : Extra M m k x) : n=k := by
  obtain ⟨g,_,_⟩ := p
  obtain ⟨t,_,_⟩ := q
  have a := (PrecioMinimo.exacto g.1.2.1).mpr g
  have b := (PrecioMinimo.exacto t.1.2.1).mpr t
  obtain ⟨z,w,v⟩ := g.2
  obtain ⟨l,u,r⟩ := t.2
  have := a.2 _ _ u r
  have := b.2 _ _ w v
  omega

theorem agregar (g : Minimo M m) (e : Primera M m k)
    (b : 24*n+17≤M) (l : m<24*n+17) (p : Primera (24*n+16) m n) :
    ∃ x, Extra M m n x := by
  have u : Nodo m := ⟨g.1,terminal g⟩
  have v : ¬Circuito M m := CadenaTecho.separados g.2.2 (i:=0) rfl
  have w : ¬Circuito (24*n+16) m := by
    rintro ⟨i,q⟩
    exact v ⟨i,crecer q (by omega)⟩
  obtain ⟨_,i,s,r,f⟩ := (exacta u (by omega : m≤24*n+16)).mpr ⟨p,w⟩
  obtain ⟨a,j,z,t,d⟩ := (exacta u g.2.1).mpr ⟨e,v⟩
  have h := crecer r (by omega : 24*n+16≤M)
  have ij : i<j := by
    apply Nat.lt_of_not_ge
    intro y
    have c := cortar t h y
    cases eq : i-j with
    | zero =>
      rw [eq] at c
      change z=s at c
      subst z
      rw [FuenteTerminal.indice d f] at a
      omega
    | succ o =>
      rw [eq] at c
      obtain ⟨x,ax,_⟩ := c
      exact sinSalida ⟨k,d,a⟩ ax
  have c := cortar h t (Nat.le_of_lt ij)
  rw [show j-i=j-i-1+1 by omega] at c
  obtain ⟨x,ax,_⟩ := c
  have q : Ruta M (i+1) m x := EmparejarTecho.sumar h (show Ruta M 1 s x from ⟨_,ax,rfl⟩)
  have rx := red ax
  have tx := recorrer h rx
  obtain ⟨y,ry,byx⟩ := sale ax
  have := g.2.2 y (.unir tx ry)
  refine ⟨x,?_,by omega,(extremos (par ax)).2,tx,CadenaTecho.separados g.2.2 q⟩
  obtain ⟨o,fo,px,_⟩ := ax
  rwa [FuenteTerminal.indice f fo]

theorem exito (g : Minimo M m) (d : iterar j m<m) (v : i≤h) (b : m<2^h)
    (u : S≤M) (p : Exito m i) (a : 3*2^i≤3^PalabrasExcursion.cuenta i m)
    (t : 3^PalabrasExcursion.cuenta i m*(2*2^h)<S*2^i) :
    ∃ n x, iterar i m=36*n+26 ∧ x<S ∧ Extra M m n x := by
  obtain ⟨k,l,_,e⟩ := AntesDelEvento.obliga g d
  have r := techo v b t
  obtain ⟨n,f,w,z⟩ := precio p (by have := g.1; omega) a
  obtain ⟨x,q⟩ := agregar g (k:=k) ⟨l,e⟩ (n:=n) (by omega) w ⟨i,z⟩
  exact ⟨n,x,f,by have := q.1.1.2.1; omega,q⟩

end RegistroCadena
#print axioms RegistroCadena.distinto
#print axioms RegistroCadena.agregar
#print axioms RegistroCadena.exito
