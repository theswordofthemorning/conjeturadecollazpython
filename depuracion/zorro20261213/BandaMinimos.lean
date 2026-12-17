/- Descartes conservando la marca y su techo, con control del
   pico hasta la primera caída y del precio mínimo de la red. -/
import TramoAcotado
namespace BandaMinimos
open Salidas PalabrasExcursion MinimosTecho EsperaMarcas SeleccionMarcas
open DemoraDiadica TramosDisjuntos CapasPrefijos MarcaAcotada TramoAcotado
open PrecioMinimo SaltoMinimo
variable {M X Y k l W q j t b c a m v D : Nat}

def Banda (M X D m : Nat) := Minimo M m ∧ m≤X ∧
    (∃ n, M<24*n+17 ∧ 24*n+17<16*M ∧ Primero (24*n+17) m) ∧
    ∃ i, i<D ∧ DosParesFinales.Primera m i ∧
      (∃ u, u<i ∧ 2*M<iterar u m) ∧ ∀ u, u≤i → iterar u m<72*M

theorem cerrar (p : Acotada M X Y k a) (g : Minimo M m) (r : m≤X) (h : Y<m)
    (e : Fecha M m a v) (s : v+2+k<D) : Banda M X D m := by
  obtain ⟨u,w,y⟩ := p.1.2
  have z : iterar (v+2) m=27*a+20 := by rw [sumar]; exact e.1.2
  have f : iterar (v+2+u) m<m := by rw [sumar,z]; omega
  obtain ⟨i,d,l⟩ := OctavaDoble.primero (P:=fun i => iterar i m<m) f
  have b : i≤v+2+u := Nat.le_of_not_lt fun q => l _ q f
  obtain ⟨camino,alto,antes,pico⟩ := ruta p e g (by omega : i≤v+2+k) d
  obtain ⟨H,t,c,o⟩ := CoberturaPrecio.hallar g camino d
  have x := g.2.1
  have j := p.2.2.1
  cases H with
  | zero => omega
  | succ H =>
    obtain ⟨n,a,_⟩ := indice ((exacto (by omega : m≤H)).mp o)
    refine ⟨g,r,⟨n,by omega,by omega,?_⟩,i,by omega,⟨d,fun j u => Nat.le_of_not_lt (l j u)⟩,
      ⟨v,antes,pico⟩,alto⟩
    rwa [show 24*n+17=H+1 by omega]

theorem transferir (r : X≤M) (u : Muchos (j+c+b) (Acotada M X Y k))
    (y : Y<2^l) (p : M*acumulada l+2*2^l*2^l<M*(b+1))
    (g : 9*(M+1)≤2*2^W) (w : 3^q≤2^W)
    (s : bosque q W 0+(c+1)*borde W<(c+1)*t) (f : t+W+2+k≤D) :
    Muchos j (Banda M X D) := by
  obtain ⟨m,v,a⟩ := elegir (Y:=Y) (h:=k) r
  have d := @distinto M X Y k m v a
  have uno : Muchos (j+c) (fun i => Acotada M X Y k i ∧ Y<m i) := by
    apply excluir u
    intro e
    have pequenos : Muchos (b+1) (fun x => Minimo M x ∧ x<2^l) := by
      refine imagen (f:=m) e ?_ (fun _ _ e t z => d e.1.1 t.1.1 z)
      rintro i ⟨t,z⟩
      exact ⟨(a i t.1).1,by omega⟩
    exact Nat.not_le.mpr p (MinimosPequenos.cantidad pequenos)
  have dos : Muchos j (fun i => (Acotada M X Y k i ∧ Y<m i) ∧ v i<t+W) := by
    apply excluir uno
    rintro ⟨F,h,e⟩
    apply Nat.not_le.mpr s
    refine demora g w (fun i => m (F i)) F (fun i => v (F i)) ?_ e
    intro i z
    obtain ⟨⟨b,_⟩,j⟩ := h i z
    obtain ⟨c,_,l⟩ := a (F i) b.1
    exact ⟨by have := c.1; omega,c.2.1,l,by omega⟩
  refine imagen (f:=m) dos ?_ (fun _ _ e t z => d e.1.1.1 t.1.1.1 z)
  rintro i ⟨⟨h,b⟩,j⟩
  obtain ⟨c,z,e⟩ := a i h.1
  exact cerrar h c z b e (by omega)

end BandaMinimos
#print axioms BandaMinimos.cerrar
#print axioms BandaMinimos.transferir
